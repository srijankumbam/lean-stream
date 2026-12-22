"""Run T-016 credit, parser and randomized-X follow-ups without regenerating v1."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import subprocess

from differential import MODES, build_harness, compare, port_info, read_trace
from flow import (CONFIG, EDA, LAKE, RESULTS, ROOT, WORK, elaborate, generate,
                  instances, run, verify_pins, wsl_path)

FOLLOWUP = ROOT / "translator/t016"
RECORDS = RESULTS / "T016"
X_SEEDS = (1, 2, 3)


def credit_cases():
    return {name + "D2": (block, params | {"decimation_p": 2})
            for name, (block, params) in instances().items()
            if block["top"] == "bsg_ready_to_credit_flow_converter"}


def save(path, result):
    path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


def credit_simulator(names):
    # The existing generated registry is outside T-016's new-instances-only scope.
    # Reuse the simulator source with a local registry for the three new graphs.
    source = (ROOT / "StreamLib/Netlist/Simulate.lean").read_text(encoding="utf-8")
    imports = "\n".join(f"import StreamLib.Netlist.Gen.{name}" for name in names)
    lookup = "\n".join(['def lookup : String → Option Graph',
                       *(f'  | "{name}" => some Gen.{name}' for name in names),
                       "  | _ => none"])
    source = source.replace("import StreamLib.Netlist.Gen.All", imports)
    source = source.replace("open StreamLib.Netlist", "open StreamLib.Netlist\n\n" + lookup)
    source = source.replace("StreamLib.Netlist.Gen.lookup", "lookup")
    path = FOLLOWUP / "Simulate.lean"
    path.write_text(source, encoding="utf-8")
    return [LAKE, "env", "lean", "-DwarningAsError=true", "--run", str(path)]


def payload_gate(port, outputs):
    for prefix, valid in [("m_axis_t", "m_axis_tvalid"), ("cmd_", "cmd_valid")]:
        if port.startswith(prefix) and port != valid and valid in outputs:
            return valid
    if port == "o_data" and "o_valid" in outputs:
        return "o_valid"
    return None


def sensitivity(name, block, params, module, executable, mode, baseline_dir, seed):
    directory = FOLLOWUP / name
    inputs, outputs, _, _ = port_info(module, block)
    original_inputs = baseline_dir / f"{mode}.stimulus.txt"
    zero = read_trace(baseline_dir / f"{mode}.rtl.txt", outputs)
    lean = read_trace(baseline_dir / f"{mode}.lean.txt", outputs)
    stim = read_trace(original_inputs, inputs)
    if zero != lean:
        raise RuntimeError(f"{name} {mode}: baseline RTL and Lean traces disagree")
    prefix = f"{mode}.unique-{seed}"
    # Keep large replay traces with the ignored Verilator build products.
    # Result JSONs retain the comparison counts and first differing rows.
    actual_inputs = executable.parent / f"{prefix}.stimulus.txt"
    trace = executable.parent / f"{prefix}.rtl.txt"
    # Use the exact driven input rows from zero completion, including stalls.
    # "replay" disables all adaptive input generation in the harness.
    run([*EDA, wsl_path(executable), "replay", wsl_path(original_inputs),
         wsl_path(actual_inputs), wsl_path(directory / "packets.txt"),
         "+verilator+rand+reset+2", f"+verilator+seed+{seed}"], trace)
    if read_trace(actual_inputs, inputs) != stim:
        raise RuntimeError(f"{name} {mode} seed {seed}: replay inputs changed")
    unique = read_trace(trace, outputs)
    ports = list(outputs)
    mismatches = dict.fromkeys(ports, 0)
    post_reset = dict.fromkeys(ports, 0)
    active = dict.fromkeys(ports, 0)
    lean_mismatches = 0
    bad_cycles = post_reset_cycles = active_cycles = 0
    first = first_post_reset = first_active = None
    gates = [payload_gate(port, outputs) for port in ports]
    rst = list(inputs).index(block["reset"])
    reset_end = next(k for k, row in enumerate(stim) if not row[rst])

    def witness(k):
        return [{"cycle": t, "inputs": dict(zip(inputs, stim[t])),
                 "zero_rtl": dict(zip(ports, zero[t])), "zero_lean": dict(zip(ports, lean[t])),
                 "unique_rtl": dict(zip(ports, unique[t]))} for t in range(max(0, k - 2), k + 1)]

    for k, (baseline, variant, expected) in enumerate(zip(zero, unique, lean)):
        lean_mismatches += variant != expected
        different = [i for i, (a, b) in enumerate(zip(baseline, variant)) if a != b]
        if not different:
            continue
        bad_cycles += 1
        if first is None:
            first = witness(k)
        for i in different:
            mismatches[ports[i]] += 1
        if k < reset_end:
            continue
        post_reset_cycles += 1
        if first_post_reset is None:
            first_post_reset = witness(k)
        active_difference = False
        for i in different:
            post_reset[ports[i]] += 1
            gate = gates[i]
            # Handshake/status outputs are always observable. Payload is
            # transaction-relevant if either simulation asserts output valid.
            if gate is None or baseline[ports.index(gate)] or variant[ports.index(gate)]:
                active[ports[i]] += 1
                active_difference = True
        if active_difference:
            active_cycles += 1
            if first_active is None:
                first_active = witness(k)
    result = dict(instance=name, block=block["top"], parameters=params, mode=mode,
                  stimulus_seed=CONFIG["seed"], verilator_seed=seed, x_initial="unique",
                  x_assign="unique", rand_reset=2, cycles=len(stim),
                  comparisons=len(stim) * len(outputs), reset_end_cycle=reset_end,
                  zero_rtl_mismatched_cycles=bad_cycles, zero_lean_mismatched_cycles=lean_mismatches,
                  post_reset_mismatched_cycles=post_reset_cycles, post_reset_active_mismatched_cycles=active_cycles,
                  port_mismatches=mismatches, post_reset_port_mismatches=post_reset,
                  post_reset_active_port_mismatches=active, first_mismatch=first,
                  first_post_reset_mismatch=first_post_reset, first_post_reset_active_mismatch=first_active,
                  baseline_stimulus=str(original_inputs.relative_to(ROOT)).replace("\\", "/"))
    print(f"{name} {mode} unique seed={seed}: differences={bad_cycles} "
          f"post_reset={post_reset_cycles} active={active_cycles}", flush=True)
    return result


def summarize():
    cases = instances() | credit_cases()
    zero_keys = [(name, mode) for name in credit_cases() for mode in MODES]
    zero_keys.append(("Parser", "protocol-aware"))
    zero = [json.loads((RECORDS / f"{name}.{mode}.json").read_text()) for name, mode in zero_keys]
    sensitivity_runs = [run for name in cases
                        for run in json.loads((RECORDS / f"{name}.x-sensitivity.json").read_text())["runs"]]
    expected = {(name, mode, seed) for name in cases
                for mode in (*MODES, *(("protocol-aware",) if name == "Parser" else ()))
                for seed in X_SEEDS}
    actual = {(r["instance"], r["mode"], r["verilator_seed"]) for r in sensitivity_runs}
    if actual != expected or len(sensitivity_runs) != len(expected):
        raise RuntimeError("incomplete or duplicate X-sensitivity records")
    summary = dict(
        instances=len(cases),
        zero_completion=dict(runs=len(zero), cycles=sum(r["cycles"] for r in zero),
                             comparisons=sum(r["comparisons"] for r in zero),
                             mismatched_cycles=sum(r["mismatches"] for r in zero),
                             mismatched_ports=sum(sum(r["port_mismatches"].values()) for r in zero)),
        protocol_aware={k: zero[-1][k] for k in ("parser_command_count", "parser_command_transfers",
                                              "parser_command_valid_cycles", "stalled_lane_cycles",
                                              "source_stability_violations")},
        x_sensitivity=dict(runs=len(sensitivity_runs), cycles=sum(r["cycles"] for r in sensitivity_runs),
                           comparisons=sum(r["comparisons"] for r in sensitivity_runs)))
    for key in ("zero_rtl_mismatched_cycles", "zero_lean_mismatched_cycles",
                "post_reset_mismatched_cycles", "post_reset_active_mismatched_cycles"):
        summary["x_sensitivity"][key] = sum(r[key] for r in sensitivity_runs)
        summary["x_sensitivity"][key + "_runs"] = sum(r[key] > 0 for r in sensitivity_runs)
    summary["x_sensitivity"]["per_instance"] = {
        name: {key: sum(r[key] for r in sensitivity_runs if r["instance"] == name)
               for key in ("zero_rtl_mismatched_cycles", "post_reset_mismatched_cycles",
                           "post_reset_active_mismatched_cycles")}
        for name in cases}
    save(RECORDS / "summary.json", summary)
    print(json.dumps(summary, indent=2), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instances", nargs="*")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--summary-only", action="store_true")
    args = parser.parse_args()
    if args.summary_only:
        if args.instances:
            parser.error("--summary-only summarizes all instances")
        summarize()
        return 0
    old, new = instances(), credit_cases()
    cases = old | new
    names = args.instances or list(cases)
    if set(names) - cases.keys() or args.jobs < 1:
        parser.error(f"choose from {list(cases)} and use positive --jobs")
    FOLLOWUP.mkdir(parents=True, exist_ok=True)
    RECORDS.mkdir(parents=True, exist_ok=True)
    verify_pins()
    versions = dict(yosys_version=subprocess.check_output([*EDA, "yosys", "-V"], text=True).strip(),
                    verilator_version=subprocess.check_output([*EDA, "verilator", "--version"], text=True).strip())
    prepared = {}
    for name in names:
        block, params = cases[name]
        if name in new:
            module = elaborate(name, block, params, FOLLOWUP / name)
            metadata = generate(name, block, module)
        else:
            module = json.loads((WORK / name / "netlist.json").read_text())["modules"][block["top"]]
            original = json.loads((RESULTS / f"{name}.axi-legal.json").read_text())
            metadata = {key: original[key] for key in ("cell_counts", "register_bits", "zero_completion")}
        prepared[name] = (block, params, module, metadata)
    new_names = [name for name in names if name in new]
    lean_command = None
    if new_names:
        run([LAKE, "build", "--wfail", *[f"+StreamLib.Netlist.Gen.{n}" for n in new_names]], FOLLOWUP / "credit-build.log")
        lean_command = credit_simulator(new_names)
    if "Parser" in names:
        run([LAKE, "build", "--wfail", "netlistSim"], FOLLOWUP / "lean-build.log")

    def evaluate(name):
        block, params, module, metadata = prepared[name]
        directory = FOLLOWUP / name
        new_modes = MODES if name in new else ("protocol-aware",) if name == "Parser" else ()
        okay = True
        if new_modes:
            executable = build_harness(name, block, params, module, directory)
            for mode in new_modes:
                okay &= compare(name, block, params, module, executable, metadata, versions, mode,
                                directory, RECORDS, lean_command if name in new else None)
        executable = build_harness(name, block, params, module, directory, "unique")
        results = []
        for mode in (*MODES, *(('protocol-aware',) if name == 'Parser' else ())):
            baseline_dir = directory if mode in new_modes else WORK / name
            for seed in X_SEEDS:
                results.append(sensitivity(name, block, params, module, executable, mode, baseline_dir, seed))
        save(RECORDS / f"{name}.x-sensitivity.json", {**versions, "pinned_commit": block["commit"], "runs": results})
        return okay

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        okay = list(pool.map(evaluate, names))
    if not args.instances:
        summarize()
    return 0 if all(okay) else 1


if __name__ == "__main__":
    raise SystemExit(main())
