"""Translate a flattened, single-clock Yosys JSON module to Lean expressions."""
import argparse
import collections
import json
from pathlib import Path

SUPPORTED = {"$mux", "$logic_not", "$logic_and", "$logic_or", "$and",
             "$or", "$not", "$eq", "$add", "$sub", "$dff"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_module(path):
    modules = json.loads(path.read_text())["modules"]
    require(len(modules) == 1, "expected one flattened module")
    return next(iter(modules.values()))


def translate_v1(module, name, zero_unknown, clock_name="clk"):
    """Translate to the shared-word graph used by the compiled simulator."""
    from graph import translate_graph
    return translate_graph(module, name, zero_unknown, clock_name, require)


def translate(module, name, zero_unknown):
    ports = module["ports"]
    cells = module["cells"]
    require(not module.get("memories"), "unmapped memories")
    require(ports["clk"]["direction"] == "input" and len(ports["clk"]["bits"]) == 1,
            "expected scalar clk")
    clock = ports["clk"]["bits"]
    lines = ["import StreamLib.Netlist.Basic", "", "namespace StreamLib.Netlist",
             "", f"def {name} : Circuit :="]
    refs = {}
    stats = collections.Counter()

    def bind(bit, expr):
        require(isinstance(bit, int) and bit not in refs, f"duplicate/invalid driver: {bit}")
        refs[bit] = expr

    def constant(bit):
        if bit in ("0", "1"):
            return "true" if bit == "1" else "false"
        require(bit == "x" and zero_unknown, f"unsupported unknown bit {bit!r}")
        return "false"

    def ref(bit):
        if isinstance(bit, str):
            return f"(.constant {constant(bit)})"
        require(bit in refs, f"undriven bit {bit}")
        return refs[bit]

    def word(bits):
        return "[" + ", ".join(map(ref, bits)) + "]"

    inputs = [(n, p["bits"]) for n, p in ports.items()
              if p["direction"] == "input" and n != "clk"]
    outputs = [(n, p["bits"]) for n, p in ports.items() if p["direction"] == "output"]
    require(all(p["direction"] in ("input", "output") for p in ports.values()), "inout port")
    offset = 0
    for port, bits in inputs:
        lines.append(f"  -- input {port}: {offset}..{offset + len(bits) - 1}")
        for bit in bits:
            bind(bit, f"(.input {offset})")
            offset += 1

    inits = {}
    for net in module["netnames"].values():
        if "init" in net["attributes"]:
            init = net["attributes"]["init"]
            require(len(init) == len(net["bits"]), "invalid init width")
            for bit, value in zip(net["bits"], reversed(init)):
                require(bit not in inits or inits[bit] == value, "conflicting init")
                inits[bit] = value

    flops = []
    initial = []
    pending = {}
    for cell_name, cell in cells.items():
        kind = cell["type"]
        require(kind in SUPPORTED, f"unsupported cell {cell_name}: {kind}")
        stats[kind] += 1
        connections = cell["connections"]
        if kind != "$dff":
            pending[cell_name] = cell
            continue
        params = cell["parameters"]
        require(set(connections) == {"CLK", "D", "Q"} and
                connections["CLK"] == clock and int(params["CLK_POLARITY"], 2) == 1,
                f"unsupported clock on {cell_name}")
        q, d = connections["Q"], connections["D"]
        require(len(q) == len(d) == int(params["WIDTH"], 2), f"invalid DFF width {cell_name}")
        lines.append(f"  -- registers {cell_name}: {len(initial)}..{len(initial) + len(q) - 1}; Q={q}")
        for bit in q:
            bind(bit, f"(.reg {len(initial)})")
            initial.append(constant(inits.get(bit, "x")))
        flops.extend(d)

    def expression(cell):
        kind = cell["type"]
        c = cell["connections"]
        p = {k: int(v, 2) for k, v in cell["parameters"].items()}
        expected = {"A", "Y"} if kind in ("$not", "$logic_not") else {"A", "B", "Y"}
        if kind == "$mux":
            expected.add("S")
        require(set(c) == expected, f"unexpected ports for {kind}")
        width = len(c["Y"])
        a = word(c["A"])
        if kind == "$mux":
            require(len(c["A"]) == len(c["B"]) == width == p["WIDTH"] and len(c["S"]) == 1,
                    "invalid mux widths")
            return f"Word.mux {ref(c['S'][0])} {a} {word(c['B'])}"
        require(p["A_WIDTH"] == len(c["A"]) and p["Y_WIDTH"] == width, "invalid A/Y widths")
        if kind == "$logic_not":
            require(width == 1, "invalid logic_not width")
            return f"[.inv (Word.nonzero {a})]"
        if kind == "$not":
            return f"(Word.resize {a} {width} {'true' if p['A_SIGNED'] else 'false'}).map Expr.inv"
        b = word(c["B"])
        require(p["B_WIDTH"] == len(c["B"]), "invalid B width")
        if kind in ("$logic_and", "$logic_or"):
            require(width == 1, "invalid logical width")
            op = "and" if kind == "$logic_and" else "or"
            return f"[.{op} (Word.nonzero {a}) (Word.nonzero {b})]"
        # Yosys binary arithmetic/bitwise ops sign-extend only if both args signed.
        signed = "true" if p["A_SIGNED"] and p["B_SIGNED"] else "false"
        size = max(len(c["A"]), len(c["B"]), width) if kind == "$eq" else width
        a = f"(Word.resize {a} {size} {signed})"
        b = f"(Word.resize {b} {size} {signed})"
        if kind == "$eq":
            require(width == 1, "invalid equality width")
            return f"[Word.equal {a} {b}]"
        if kind in ("$and", "$or"):
            return f"Word.bitwise Expr.{kind[1:]} {a} {b}"
        return f"Word.{kind[1:]} {a} {b}"

    index = 0
    while pending:
        ready = [(n, c) for n, c in pending.items()
                 if all(isinstance(b, str) or b in refs
                        for p, bs in c["connections"].items()
                        if p != "Y" for b in bs)]
        require(ready, f"combinational cycle or undriven nets: {list(pending)}")
        for cell_name, cell in ready:
            value = expression(cell)
            var = f"w{index}"
            lines.append(f"  -- {cell_name} {cell['type']}")
            lines.append(f"  let {var} := {value}")
            for i, bit in enumerate(cell["connections"]["Y"]):
                bind(bit, f"(Word.bit {var} {i})")
            del pending[cell_name]
            index += 1

    def port_list(entries):
        return "[" + ", ".join(f'⟨{json.dumps(n)}, {len(bs)}⟩' for n, bs in entries) + "]"

    lines.extend(["  { inputs := " + port_list(inputs),
                  "    outputs := " + port_list(outputs),
                  "    initial := [" + ", ".join(initial) + "]",
                  "    data := " + word([b for _, bs in outputs for b in bs]),
                  "    next := " + word(flops) + " }",
                  "", "end StreamLib.Netlist", ""])
    return "\n".join(lines), stats, len(initial)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("json", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--name", required=True)
    parser.add_argument("--graph", action="store_true", help="emit the v1 shared-word graph")
    parser.add_argument("--clock", default="clk", help="positive-edge clock port for graph translation")
    parser.add_argument("--zero-unknown", action="store_true",
                        help="resolve X and missing register initial values to zero (two-state simulation)")
    args = parser.parse_args()
    if args.graph:
        source, stats, registers, unknowns = translate_v1(
            load_module(args.json), args.name, args.zero_unknown, args.clock)
        print(f"zero completion: {dict(unknowns)}")
    else:
        source, stats, registers = translate(load_module(args.json), args.name, args.zero_unknown)
    args.output.write_text(source, encoding="utf-8")
    print(f"{args.name}: {sum(stats.values())} cells, {registers} register bits; {dict(sorted(stats.items()))}; zero_unknown={args.zero_unknown}")


if __name__ == "__main__":
    main()
