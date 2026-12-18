"""Emit a checked, topologically ordered Lean graph for word-level Yosys cells."""

from collections import Counter

OPS = {
    "$mux": "mux", "$pmux": "pmux", "$logic_not": "logicNot",
    "$logic_and": "logicAnd", "$logic_or": "logicOr",
    "$reduce_or": "reduceOr", "$reduce_bool": "reduceOr",
    "$not": "inv", "$and": "and", "$or": "or", "$eq": "eq",
    "$ne": "ne", "$lt": "lt", "$le": "le", "$gt": "gt", "$ge": "ge",
    "$add": "add", "$sub": "sub", "$mul": "mul", "$neg": "neg",
    "$shl": "shl", "$shift": "shift", "$shiftx": "shiftx"
}
UNARY = {"$logic_not", "$reduce_or", "$reduce_bool", "$not", "$neg"}
PREDICATES = {"$logic_not", "$logic_and", "$logic_or", "$reduce_or",
              "$reduce_bool", "$eq", "$ne", "$lt", "$le", "$gt", "$ge"}


def translate_graph(module, name, zero_unknown, clock_name, require):
    import json
    ports, cells = module["ports"], module["cells"]
    require(not module.get("memories"), "unmapped memories")
    require(clock_name in ports and ports[clock_name]["direction"] == "input"
            and len(ports[clock_name]["bits"]) == 1, "expected scalar clock")
    clock = ports[clock_name]["bits"]
    require(all(p["direction"] in ("input", "output") for p in ports.values()), "inout port")
    inputs = [(n, p["bits"]) for n, p in ports.items()
              if p["direction"] == "input" and n != clock_name]
    outputs = [(n, p["bits"]) for n, p in ports.items() if p["direction"] == "output"]
    refs = {}
    unknowns = Counter()
    offset = 2

    def bind(bit):
        nonlocal offset
        require(isinstance(bit, int) and bit not in refs, f"duplicate/invalid driver: {bit}")
        refs[bit] = offset
        offset += 1

    def constant(bit):
        if bit in ("0", "1"):
            return int(bit)
        require(bit == "x" and zero_unknown, f"unsupported unknown bit {bit!r}")
        unknowns["x"] += 1
        return 0

    def ref(bit):
        if isinstance(bit, str):
            return constant(bit)
        require(bit in refs, f"undriven bit {bit}")
        return refs[bit]

    def array(bits):
        return "#[" + ", ".join(str(ref(bit)) for bit in bits) + "]"

    def boolean(b):
        return "true" if b else "false"

    for _, bits in inputs:
        for bit in bits:
            bind(bit)
    inits = {}
    for net in module["netnames"].values():
        if "init" in net["attributes"]:
            init = net["attributes"]["init"]
            require(len(init) == len(net["bits"]), "invalid init width")
            for bit, value in zip(net["bits"], reversed(init)):
                require(bit not in inits or inits[bit] == value, "conflicting init")
                inits[bit] = value
    initial, flops, pending = [], [], {}
    stats = Counter()
    for cell_name, cell in cells.items():
        kind = cell["type"]
        require(kind == "$dff" or kind in OPS, f"unsupported cell {cell_name}: {kind}")
        if kind in ("$pmux", "$shiftx"):
            require(zero_unknown, f"{kind} can produce undefined bits; explicit zero completion required")
        stats[kind] += 1
        con = cell["connections"]
        if kind != "$dff":
            pending[cell_name] = cell
            continue
        p = cell["parameters"]
        require(set(con) == {"CLK", "D", "Q"} and con["CLK"] == clock
                and int(p["CLK_POLARITY"], 2) == 1, f"unsupported clock on {cell_name}")
        q, d = con["Q"], con["D"]
        require(len(q) == len(d) == int(p["WIDTH"], 2), f"invalid DFF width {cell_name}")
        for bit in q:
            bind(bit)
            if bit not in inits:
                unknowns["uninitialized_register"] += 1
                require(zero_unknown, f"uninitialized register {bit}")
                initial.append("false")
            else:
                initial.append(boolean(constant(inits[bit])))
        flops.extend(d)

    def render(cell):
        kind, con = cell["type"], cell["connections"]
        p = {k: int(v, 2) for k, v in cell["parameters"].items()}
        a, b, s, y = con["A"], con.get("B", []), con.get("S", []), con["Y"]
        width = len(y)
        require(width > 0 and len(a) > 0, "empty port")
        expected = {"A", "Y"} if kind in UNARY else {"A", "B", "Y"}
        if kind in ("$mux", "$pmux"):
            expected.add("S")
            require(width == len(a) == p["WIDTH"], "bad mux width")
            require(len(b) == width * len(s) and len(s) > 0, "bad mux select width")
            require(len(s) == (1 if kind == "$mux" else p["S_WIDTH"]), "bad select width")
        else:
            require(len(a) == p["A_WIDTH"] and width == p["Y_WIDTH"], "bad A/Y width")
            require(p["A_SIGNED"] in (0, 1), "invalid A_SIGNED")
            if kind not in UNARY:
                require(len(b) == p["B_WIDTH"] and len(b) > 0, "bad B width")
                require(p["B_SIGNED"] in (0, 1), "invalid B_SIGNED")
            if kind in PREDICATES:
                require(width == 1, "bad predicate width")
        require(set(con) == expected, f"unexpected ports for {kind}")
        return (f"  ⟨.{OPS[kind]}, {array(a)}, {array(b)}, {array(s)}, {width}, "
                f"{boolean(p.get('A_SIGNED', 0))}, {boolean(p.get('B_SIGNED', 0))}⟩")

    rendered = []
    while pending:
        ready = [(n, c) for n, c in pending.items()
                 if all(isinstance(b, str) or b in refs
                        for p, bs in c["connections"].items() if p != "Y" for b in bs)]
        require(ready, f"combinational cycle or undriven nets: {list(pending)[:10]}")
        for n, cell in ready:
            rendered.append(render(cell))
            for bit in cell["connections"]["Y"]:
                bind(bit)
            del pending[n]

    def port_list(entries):
        return "[" + ", ".join(f"⟨{json.dumps(n)}, {len(bs)}⟩" for n, bs in entries) + "]"

    lines = ["import StreamLib.Netlist.Graph", "", "namespace StreamLib.Netlist.Gen", "",
             "set_option maxRecDepth 10000", "set_option maxHeartbeats 0", ""]
    chunks = []
    for k in range(0, len(rendered), 64):
        chunk = f"{name}Cells{k // 64}"
        chunks.append(chunk)
        lines.extend([f"private def {chunk} : Array Cell := #[",
                      ",\n".join(rendered[k:k + 64]), "]", ""])
    cell_array = " ++ ".join(chunks) or "#[]"
    lines.extend([f"def {name} : Graph :=",
                  "  { inputs := " + port_list(inputs),
                  "    outputs := " + port_list(outputs),
                  "    initial := #[" + ", ".join(initial) + "]",
                  "    cells := " + cell_array,
                  "    data := " + array([b for _, bs in outputs for b in bs]),
                  "    next := " + array(flops) + " }", "",
                  "end StreamLib.Netlist.Gen", ""])
    return "\n".join(lines), stats, len(initial), unknowns
