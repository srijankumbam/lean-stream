"""Seeded stimuli, Verilator harness, and full-port trace comparison."""
import json
import random

from flow import CONFIG, ROOT, WORK, RESULTS, EDA, rtl_args, run, wsl_path

MODES = ("axi-legal", "unconstrained")


def port_info(module, block):
    inputs = {n: len(p["bits"]) for n, p in module["ports"].items()
              if p["direction"] == "input" and n != block["clock"]}
    outputs = {n: len(p["bits"]) for n, p in module["ports"].items()
               if p["direction"] == "output"}
    if any(w > 64 or w < 1 for w in (*inputs.values(), *outputs.values())):
        raise ValueError("harness requires scalar ports of 1..64 bits")
    source = block["source"]
    if source == "axis":
        source = dict(valid="s_axis_tvalid", ready="s_axis_tready",
                      payload=[n for n in inputs if n.startswith("s_axis_t") and n != "s_axis_tvalid"],
                      sink_ready="m_axis_tready")
    lanes = inputs[source["valid"]]
    if outputs[source["ready"]] != lanes:
        raise ValueError("valid and ready lane counts differ")
    if any(inputs[n] % lanes for n in source["payload"]):
        raise ValueError("payload is not lane-aligned")
    return inputs, outputs, source, lanes


def write_candidates(path, inputs, source, block, mode):
    rng = random.Random(CONFIG["seed"])
    lanes = inputs[source["valid"]]
    with path.open("w", encoding="ascii") as f:
        for cycle in range(CONFIG["cycles"]):
            row = {n: rng.getrandbits(w) for n, w in inputs.items()}
            row[block["reset"]] = int(cycle < 2 or (mode == "unconstrained" and cycle % 1000 == 999))
            # Long fill/drain bursts plus independent randomized lanes and stalls.
            if cycle % 256 < 80:
                row[source["valid"]] = (1 << lanes) - 1
                row[source["sink_ready"]] = 0
            elif cycle % 256 < 160:
                row[source["valid"]] = 0
                row[source["sink_ready"]] = 1
            if mode == "axi-legal" and row[block["reset"]]:
                row[source["valid"]] = 0
            f.write(" ".join(str(row[n]) for n in inputs) + "\n")


def write_packets(path):
    """Seeded valid MoldUDP64 messages plus heartbeat and malformed packets."""
    rng = random.Random(CONFIG["seed"])
    sizes = {"A": 36, "F": 40, "E": 31, "C": 36, "X": 23, "D": 19, "U": 35}
    sequence = 1
    written = 0
    with path.open("w", encoding="ascii") as f:
        for index in range(CONFIG["cycles"]):
            kind = rng.choice(list(sizes))
            msg = bytes([ord(kind)]) + rng.randbytes(sizes[kind] - 1)
            header = rng.randbytes(10) + sequence.to_bytes(8, "big")
            if index % 11 == 0:
                packet = header + b"\0\0"
            else:
                packet = header + b"\0\1" + len(msg).to_bytes(2, "big") + msg
                sequence += 1
                if index % 13 == 0:
                    packet = packet[:-2]
            for k, byte in enumerate(packet):
                f.write(f"{byte} {int(k == len(packet) - 1)}\n")
            written += len(packet)
            if written > CONFIG["cycles"]:
                break


def build_harness(name, block, params, module):
    directory = WORK / name
    inputs, outputs, source, lanes = port_info(module, block)
    idx = {n: k for k, n in enumerate(inputs)}
    valid, ready = source["valid"], source["ready"]
    payload = [valid, *source["payload"]]
    declarations = []
    for n in payload:
        width = inputs[n] // lanes
        mask = (1 << width) - 1
        declarations.append(f"                mask = UINT64_C({mask}) << ({width} * lane);\n"
                            f"                row[{idx[n]}] = (row[{idx[n]}] & ~mask) | (previous[{idx[n]}] & mask);")
    hold = "\n".join(declarations)
    drive = "\n".join(f"        dut.{n} = row[{k}];" for n, k in idx.items())
    observe = ' << " " << '.join(f"uint64_t(dut.{n})" for n in outputs)
    parser = block["top"] == "parser_top"
    packet_setup = packet_drive = packet_advance = ""
    if parser:
        write_packets(directory / "packets.txt")
        packet_setup = """std::ifstream packet(argv[4]);
    uint64_t byte = 0, last = 0;
    if (legal && !(packet >> byte >> last)) return 3;"""
        packet_drive = f"if (legal) {{ row[{idx['s_tdata']}] = byte; row[{idx['s_tlast']}] = last; }}"
        packet_advance = f"""if (legal && !row[{idx[block['reset']]}] && row[{idx[valid]}] && dut.{ready})
            if (!(packet >> byte >> last)) return 3;"""
    credit_setup = credit_drive = credit_update = ""
    if block["top"] == "bsg_ready_to_credit_flow_converter":
        credit_setup = f"int credits = {params['credit_initial_p']};"
        credit_drive = f"if (legal && credits >= {params['credit_max_val_p']}) row[{idx['credit_i']}] = 0;"
        credit_update = f"""if (legal) {{
            if (row[{idx[block['reset']]}]) credits = {params['credit_initial_p']};
            else credits += int(row[{idx['credit_i']}]) - int(dut.v_o);
        }}"""
    cpp = directory / "harness.cpp"
    top = block["top"]
    cpp.write_text(f"""#include "V{top}.h"
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>

int main(int argc, char** argv) {{
    if (argc != 5) return 2;
    bool legal = std::string(argv[1]) == "axi-legal";
    V{top} dut;
    std::ifstream candidates(argv[2]);
    std::ofstream stimulus(argv[3]);
    if (!candidates || !stimulus) return 2;
    {packet_setup}
    {credit_setup}
    std::array<uint64_t, {len(inputs)}> row{{}}, previous{{}};
    uint64_t stalled = 0;
    for (int cycle = 0; cycle < {CONFIG["cycles"]}; ++cycle) {{
        for (auto& value : row) if (!(candidates >> value)) return 2;
        {packet_drive}
        if (legal && !row[{idx[block['reset']]}]) {{
            for (unsigned lane = 0; lane < {lanes}; ++lane) {{
                if (!(stalled & (UINT64_C(1) << lane))) continue;
                uint64_t mask;
{hold}
            }}
        }}
        {credit_drive}
        dut.{block["clock"]} = 0;
{drive}
        dut.eval();
        for (unsigned k = 0; k < row.size(); ++k) {{
            if (k) stimulus << ' ';
            stimulus << row[k];
        }}
        stimulus << '\\n';
        std::cout << {observe} << '\\n';
        stalled = row[{idx[valid]}] & ~uint64_t(dut.{ready});
        if (row[{idx[block['reset']]}]) stalled = 0;
        previous = row;
        {packet_advance}
        {credit_update}
        dut.{block["clock"]} = 1;
        dut.eval();
    }}
    dut.final();
}}
""", encoding="ascii")
    options, files = rtl_args(block)
    obj = directory / "obj_dir"
    obj.mkdir(exist_ok=True)
    cmd = [*EDA, "verilator", "--cc", "--exe", "--build", "-j", "2",
           "--top-module", top, "--Mdir", wsl_path(obj), "--x-initial", "0",
           "--x-assign", "0", "-Wno-fatal", *options,
           *[f"-G{k}={v}" for k, v in params.items()], *files, wsl_path(cpp)]
    run(cmd, directory / "verilator.log")
    return obj / f"V{top}"


def read_trace(path, ports):
    rows = [list(map(int, line.split())) for line in path.read_text().splitlines()]
    if len(rows) != CONFIG["cycles"]:
        raise ValueError(f"{path}: expected {CONFIG['cycles']} rows, got {len(rows)}")
    for row in rows:
        if len(row) != len(ports) or any(not 0 <= v < 2**w for v, w in zip(row, ports.values())):
            raise ValueError(f"{path}: invalid row {row}")
    return rows


def compare(name, block, params, module, executable, metadata, versions, mode):
    directory = WORK / name
    inputs, outputs, source, lanes = port_info(module, block)
    candidates = directory / f"{mode}.candidates.txt"
    stimulus = directory / f"{mode}.stimulus.txt"
    rtl_path = directory / f"{mode}.rtl.txt"
    lean_path = directory / f"{mode}.lean.txt"
    write_candidates(candidates, inputs, source, block, mode)
    run(["wsl", wsl_path(executable), mode, wsl_path(candidates),
         wsl_path(stimulus), wsl_path(directory / "packets.txt")], rtl_path)
    run([str(ROOT / ".lake/build/bin/netlistSim.exe"), name, str(stimulus)], lean_path)
    rtl, lean, stim = read_trace(rtl_path, outputs), read_trace(lean_path, outputs), read_trace(stimulus, inputs)
    mismatches = dict.fromkeys(outputs, 0)
    bad_cycles = 0
    first = None
    violations = 0
    stalls = 0
    vi, ri = list(inputs).index(source["valid"]), list(outputs).index(source["ready"])
    rst = list(inputs).index(block["reset"])
    for k, (a, b, current) in enumerate(zip(rtl, lean, stim)):
        diff = [n for n, x, y in zip(outputs, a, b) if x != y]
        if diff:
            bad_cycles += 1
            for n in diff:
                mismatches[n] += 1
            if first is None:
                first = [{"cycle": t, "inputs": dict(zip(inputs, stim[t])),
                          "rtl": dict(zip(outputs, rtl[t])), "lean": dict(zip(outputs, lean[t]))}
                         for t in range(max(0, k - 2), k + 1)]
        if k and not current[rst] and not stim[k-1][rst]:
            previous = stim[k-1]
            held = previous[vi] & ~rtl[k-1][ri]
            for lane in range(lanes):
                if not held & (1 << lane):
                    continue
                stalls += 1
                for n in [source["valid"], *source["payload"]]:
                    width = inputs[n] // lanes
                    mask = ((1 << width) - 1) << (lane * width)
                    p = list(inputs).index(n)
                    if (previous[p] ^ current[p]) & mask:
                        violations += 1
                        break
    if mode == "axi-legal" and violations:
        raise RuntimeError(f"{name}: {violations} source-stability violations")
    result = dict(instance=name, block=block["top"], parameters=params, mode=mode,
                  cycles=len(stim), seed=CONFIG["seed"], mismatches=bad_cycles,
                  comparisons=len(stim)*len(outputs), port_mismatches=mismatches, first_mismatch=first,
                  stalled_lane_cycles=stalls, source_stability_violations=violations,
                  pinned_commit=block["commit"], **versions, **metadata)
    if "cmd_valid" in outputs:
        result["parser_command_valid_cycles"] = sum(r[list(outputs).index("cmd_valid")] for r in rtl)
    RESULTS.mkdir(parents=True, exist_ok=True)
    (RESULTS / f"{name}.{mode}.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"{name} {mode}: cycles={len(stim)} comparisons={result['comparisons']} "
          f"mismatches={bad_cycles} stalls={stalls} stability_violations={violations}", flush=True)
    return bad_cycles == 0
