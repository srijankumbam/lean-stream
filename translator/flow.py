"""Elaborate configured RTL and compare compiled Lean and Verilator simulations."""
import argparse
import collections
import json
import os
from pathlib import Path
import subprocess
import sys
from yosys2lean import translate_v1

ROOT = Path(__file__).resolve().parent.parent
CONFIG = json.loads((ROOT / "translator/instances.json").read_text(encoding="utf-8-sig"))
WORK = ROOT / "translator/v1"
GEN = ROOT / "StreamLib/Netlist/Gen"
RESULTS = ROOT / "eval/results/translator"
EDA = ["wsl", "bash", "scripts/eda.sh"]
LAKE = str(Path(os.environ["USERPROFILE"]) / ".elan/bin/lake.exe")


def wsl_path(path):
    return "/mnt/" + path.drive[0].lower() + path.as_posix()[2:]


def run(cmd, log):
    with log.open("wb") as out:
        subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, check=True, cwd=ROOT)


def verify_pins():
    for repo, commit in dict((b["repo"], b["commit"]) for b in CONFIG["blocks"]).items():
        actual = subprocess.check_output(
            ["git", "-C", str(Path(CONFIG["rtl_root"]) / repo), "rev-parse", "HEAD"],
            text=True).strip()
        print(f"{repo}: {actual}", flush=True)
        if actual != commit:
            raise RuntimeError(f"pin mismatch: {repo}: expected {commit}, got {actual}")


def instances():
    return {name: (block, block["parameters"] | params)
            for block in CONFIG["blocks"] for name, params in block["instances"].items()}


def rtl_args(block):
    base = Path(CONFIG["rtl_root"]) / block["repo"]
    options = [f"-I{wsl_path(base / p)}" for p in block["includes"]]
    options += [f"-D{d}" for d in block["defines"]]
    files = [wsl_path(base / p) for p in block["files"]]
    return options, files


def elaborate(name, block, params, directory=None):
    directory = directory or WORK / name
    directory.mkdir(parents=True, exist_ok=True)
    options, files = rtl_args(block)
    top = block["top"]
    plugin = []
    if block["frontend"] == "read_slang":
        plugin = ["-m", "slang"]
        read = ["read_slang", "--top", top, *options, *files]
        hierarchy = ["hierarchy", "-top", top]
    else:
        read = ["read_verilog", "-sv", *options, *files]
        hierarchy = ["chparam"]
        for key, value in params.items():
            hierarchy.extend(["-set", key, str(value)])
        hierarchy.append(top)
    path = directory / "netlist.json"
    script = directory / "design.ys"
    script.write_text("\n".join([" ".join(read), " ".join(hierarchy),
                                f"prep -top {top}", "flatten -noscopeinfo", "memory_map", f"rename -top {top}",
                                "opt_expr", "opt_clean", "check -assert",
                                f"write_json {wsl_path(path)}", ""]), encoding="ascii")
    run([*EDA, "yosys", *plugin, "-Q", "-T", "-s", wsl_path(script)], directory / "yosys.log")
    modules = json.loads(path.read_text())["modules"]
    if set(modules) != {top}:
        raise ValueError(f"unexpected modules: {list(modules)}")
    module = modules[top]
    counts = collections.Counter(c["type"] for c in module["cells"].values())
    print(f"{name}: {dict(sorted(counts.items()))}", flush=True)
    return module


def generate(name, block, module):
    GEN.mkdir(parents=True, exist_ok=True)
    source, counts, registers, unknowns = translate_v1(
        module, name, True, block["clock"])
    (GEN / f"{name}.lean").write_text(source, encoding="utf-8")
    return dict(cell_counts=dict(counts), register_bits=registers, zero_completion=dict(unknowns))


def registry():
    names = list(instances())
    # A single-instance run also works before the other graphs have been generated.
    names = [n for n in names if (GEN / f"{n}.lean").is_file()]
    lines = [f"import StreamLib.Netlist.Gen.{n}" for n in names]
    lines += ["", "namespace StreamLib.Netlist.Gen", "",
              "def lookup : String → Option Graph"]
    lines += [f'  | "{n}" => some {n}' for n in names]
    lines += ["  | _ => none", "", "end StreamLib.Netlist.Gen", ""]
    (GEN / "All.lean").write_text("\n".join(lines), encoding="utf-8")


def main():
    from concurrent.futures import ThreadPoolExecutor
    from differential import MODES, build_harness, compare

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instances", nargs="*")
    parser.add_argument("--elaborate-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    cases = instances()
    if set(args.instances) - cases.keys():
        parser.error(f"valid instances: {list(cases)}")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    verify_pins()
    versions = dict(
        yosys_version=subprocess.check_output([*EDA, "yosys", "-V"], text=True).strip(),
        verilator_version=subprocess.check_output([*EDA, "verilator", "--version"], text=True).strip())
    prepared = {}
    for name in args.instances or cases:
        block, params = cases[name]
        module = elaborate(name, block, params)
        prepared[name] = (block, params, module, generate(name, block, module))
    registry()
    if args.elaborate_only:
        return
    run([LAKE, "build", "--wfail", "netlistSim"], WORK / "lean-build.log")

    def evaluate(name):
        block, params, module, metadata = prepared[name]
        try:
            executable = build_harness(name, block, params, module)
            results = [compare(name, block, params, module, executable, metadata, versions, mode)
                       for mode in MODES]
            return all(results)
        except Exception as error:
            print(f"{name}: failed: {error}", flush=True)
            return False

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(evaluate, prepared))
    sys.exit(0 if all(results) else 1)


if __name__ == "__main__":
    main()



