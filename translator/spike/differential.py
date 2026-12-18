"""Run the same pre-edge stimulus on Lean and Verilator; preserve all traces."""
import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import sys

SPIKE = Path("translator/spike")
RTL = "/mnt/c/dev/scratch/rtl/verilog-axis/rtl"
COMMON = dict(DATA_WIDTH=8, KEEP_ENABLE=0, LAST_ENABLE=1, ID_ENABLE=0,
              DEST_ENABLE=0, USER_ENABLE=0)
CASES = {"skid": ("axis_register", "REG_TYPE", 2),
         "simple": ("axis_register", "REG_TYPE", 1),
         "fifo4": ("axis_fifo", "DEPTH", 4),
         "fifo8": ("axis_fifo", "DEPTH", 8)}
CYCLES = 10000
SEED = 6006


def run(cmd, output):
    with output.open("wb") as log:
        result = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"exit {result.returncode}: {cmd}; see {output}")


def test(name):
    top, param, value = CASES[name]
    module = json.loads((SPIKE / f"{name}.json").read_text())["modules"][top]
    ports = module["ports"]
    inputs = [(n, len(p["bits"])) for n, p in ports.items()
              if p["direction"] == "input" and n != "clk"]
    outputs = [n for n, p in ports.items() if p["direction"] == "output"]
    rng = random.Random(SEED)
    stimulus = SPIKE / f"{name}.stimulus.txt"
    with stimulus.open("w", encoding="ascii") as f:
        for cycle in range(CYCLES):
            row = {n: rng.randrange(2**w) for n, w in inputs}
            row["rst"] = int(cycle < 2 or cycle % 1000 == 999)
            # Periodic bursts of valid and backpressure exercise full/empty queues.
            if cycle % 100 < 20:
                row.update(s_axis_tvalid=1, m_axis_tready=0)
            elif cycle % 100 < 40:
                row.update(s_axis_tvalid=0, m_axis_tready=1)
            f.write(" ".join(str(row[n]) for n, _ in inputs) + "\n")

    cpp = SPIKE / f"{name}.cpp"
    drive = "\n".join(f"        if (!(std::cin >> value)) return 2; dut.{n} = value;"
                      for n, _ in inputs)
    observe = ' << " " << '.join(f"unsigned(dut.{n})" for n in outputs)
    cpp.write_text(f"""#include "V{top}.h"
#include <iostream>
int main() {{
    V{top} dut;
    unsigned value;
    for (int cycle = 0; cycle < {CYCLES}; ++cycle) {{
        dut.clk = 0;
{drive}
        dut.eval();
        std::cout << {observe} << '\\n';
        dut.clk = 1;
        dut.eval();
    }}
    dut.final();
}}
""", encoding="ascii")
    obj = SPIKE / "obj_dir" / name
    obj.mkdir(parents=True, exist_ok=True)
    # The wrapper selects the pinned OSS CAD Suite in WSL.
    run(["wsl", "bash", "scripts/eda.sh", "verilator", "--cc", "--exe",
         "--build", "-j", "2", "--top-module", top, "--Mdir", obj.as_posix(),
         "--x-initial", "0", "--x-assign", "0", "-Wno-fatal",
         *[f"-G{k}={v}" for k, v in (COMMON | {param: value}).items()],
         f"{RTL}/{top}.v", f"/mnt/c/dev/lean-stream/{cpp.as_posix()}"],
        SPIKE / f"{name}.verilator.log")
    rtl_trace = SPIKE / f"{name}.rtl.txt"
    with stimulus.open("rb") as inp, rtl_trace.open("wb") as out:
        subprocess.run(["wsl", "./" + (obj / f"V{top}").as_posix()],
                       stdin=inp, stdout=out, check=True)
    lean_trace = SPIKE / f"{name}.lean.txt"
    lake = Path(os.environ["USERPROFILE"]) / ".elan/bin/lake.exe"
    run([str(lake), "env", "lean", "-DwarningAsError=true", "--run",
         str(SPIKE / "Simulate.lean"), name, str(stimulus)], lean_trace)
    rtl = rtl_trace.read_text().splitlines()
    lean = lean_trace.read_text().splitlines()
    if len(rtl) != CYCLES or len(lean) != CYCLES:
        raise RuntimeError(f"trace lengths: RTL {len(rtl)}, Lean {len(lean)}")
    mismatches = dict.fromkeys(outputs, 0)
    bad_cycles = 0
    for cycle, (a, b) in enumerate(zip(rtl, lean)):
        av, bv = list(map(int, a.split())), list(map(int, b.split()))
        if len(av) != len(outputs) or len(bv) != len(outputs):
            raise RuntimeError(f"wrong output count at {cycle}")
        different = [n for n, x, y in zip(outputs, av, bv) if x != y]
        if different:
            bad_cycles += 1
            for n in different:
                mismatches[n] += 1
            if bad_cycles <= 5:
                print(f"{name} cycle {cycle}: RTL={av} Lean={bv} differing={different}", flush=True)
    print(f"{name}: seed={SEED}, cycles={CYCLES}, outputs/cycle={len(outputs)}, "
          f"comparisons={CYCLES*len(outputs)}, mismatched_cycles={bad_cycles}, "
          f"port_mismatches={mismatches}", flush=True)
    return bad_cycles == 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", metavar="CASE")
    args = parser.parse_args()
    if any(name not in CASES for name in args.cases):
        parser.error(f"valid cases: {list(CASES)}")
    results = [test(name) for name in (args.cases or CASES)]
    sys.exit(0 if all(results) else 1)
