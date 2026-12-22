#!/usr/bin/env python3
"""
T-022 / V-002 (T14-2) scaling test for parametric strengthening invariants.

Tests the exact unchanged invariant files in `baseline/invariants/` at larger
parameter sizes beyond the T-011/T-014 smoke sweep points:
  - axis_fifo              DEPTH = 16, 32 (RAM_PIPELINE = 1, DATA_WIDTH = 8)
  - axis_srl_fifo          DEPTH = 16, 32 (DATA_WIDTH = 8)
  - axis_pipeline_register LENGTH = 8 (REG_TYPE = 1, 2, DATA_WIDTH = 8)

Each job runs both:
  1. k = 1 (minimal 1-induction depth)
  2. baseline SBY unrolling depth formula: max(20, LAT + 10)

Writes new per-job JSON records and `scaling_metrics.json` into a separate
subdirectory (default: `eval/results/baseline/scaling_t022/`) so T-011/T-014
result files and `sweep.py --summary` remain untouched.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import shlex
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "baseline") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "baseline"))

import run_strengthened as rs  # noqa: E402
import sweep as base_sweep  # noqa: E402

DEFAULT_SCALING_DIR = base_sweep.DEFAULT_RESULTS_DIR / "scaling_t022"
DEFAULT_RUNS_DIR = REPO_ROOT / "baseline" / "runs_scaling"


def scaling_jobs() -> list[dict[str, Any]]:
    jobs: list[dict[str, Any]] = []

    for depth in (16, 32):
        # axis_fifo: CAP = DEPTH + RAM_PIPELINE + 1, LAT = DEPTH + RAM_PIPELINE, ACC = 1
        bounds_fifo = {"cap": depth + 2, "lat": depth + 1, "acc": 1}
        for prop in ("accept", "latency", "safety"):
            jobs.append(
                {
                    "block": "axis_fifo",
                    "params": {"DATA_WIDTH": 8, "DEPTH": depth, "RAM_PIPELINE": 1},
                    "bounds": bounds_fifo,
                    "property": prop,
                    "baseline_sby_depth": max(20, bounds_fifo["lat"] + 10),
                }
            )

        # axis_srl_fifo: CAP = DEPTH, LAT = max(1, DEPTH - 1), ACC = 1
        bounds_srl = {"cap": depth, "lat": max(1, depth - 1), "acc": 1}
        for prop in ("out_stable", "accept", "latency", "safety"):
            jobs.append(
                {
                    "block": "axis_srl_fifo",
                    "params": {"DATA_WIDTH": 8, "DEPTH": depth},
                    "bounds": bounds_srl,
                    "property": prop,
                    "baseline_sby_depth": max(20, bounds_srl["lat"] + 10),
                }
            )

    for rt in (1, 2):
        length = 8
        cap = 2 * length if rt > 1 else length
        lat = (2 * length - 1) if rt > 1 else (2 * (length - 1))
        acc = length
        bounds_pipe = {"cap": cap, "lat": lat, "acc": acc}
        for prop in ("accept", "latency", "safety"):
            jobs.append(
                {
                    "block": "axis_pipeline_register",
                    "params": {"DATA_WIDTH": 8, "REG_TYPE": rt, "LENGTH": length},
                    "bounds": bounds_pipe,
                    "property": prop,
                    "baseline_sby_depth": max(20, lat + 10),
                }
            )

    return jobs


def maybe_reexec_in_wsl() -> None:
    if sys.platform != "win32":
        return
    wsl_script = base_sweep.win_to_wsl_path(str(Path(__file__).resolve()))
    wsl_cwd = base_sweep.win_to_wsl_path(str(REPO_ROOT))
    args = []
    i = 1
    while i < len(sys.argv):
        arg = sys.argv[i]
        if arg in ("--rtl-root", "--results-dir", "--runs-dir") and i + 1 < len(sys.argv):
            args.append(arg)
            args.append(base_sweep.win_to_wsl_path(sys.argv[i + 1]))
            i += 2
            continue
        args.append(arg)
        i += 1
    cmd_str = (
        "export PATH=$HOME/tools/oss-cad-suite/bin:$PATH; "
        f"cd {shlex.quote(wsl_cwd)} && exec python3 {shlex.quote(wsl_script)} "
        + " ".join(shlex.quote(a) for a in args)
    )
    proc = subprocess.run(["wsl", "-d", "Ubuntu", "-e", "bash", "-lc", cmd_str])
    sys.exit(proc.returncode)


def param_tag(params: dict[str, int]) -> str:
    return "_".join(f"{k}{params[k]}" for k in sorted(params))


def main() -> None:
    maybe_reexec_in_wsl()

    parser = argparse.ArgumentParser(description="T-022 scaling tests for parametric strengthening invariants")
    parser.add_argument("--rtl-root", type=Path, default=Path("/mnt/c/dev/scratch/rtl"))
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_SCALING_DIR)
    parser.add_argument("--runs-dir", type=Path, default=DEFAULT_RUNS_DIR)
    parser.add_argument("--smt-solver", default="bitwuzla", choices=("bitwuzla", "boolector", "z3"))
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--overwrite-metrics", action="store_true")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--keep-runs", action="store_true")
    args = parser.parse_args()

    summary_path = args.results_dir / "scaling_metrics.json"
    rs.check_metrics_write_guard(summary_path, args.overwrite_metrics)

    args.results_dir.mkdir(parents=True, exist_ok=True)
    jobs = scaling_jobs()
    tool_versions = base_sweep.collect_tool_versions()
    machine = base_sweep.collect_machine_info()
    pinned_commits = base_sweep.collect_pinned_commits(args.rtl_root)

    print(f"Scaling sweep: {len(jobs)} jobs (k=1 and baseline sby_depth, timeout={args.timeout}s)", flush=True)

    rows: list[dict[str, Any]] = []
    k1_counts: dict[str, int] = {}
    bd_counts: dict[str, int] = {}

    for idx, j in enumerate(jobs, 1):
        block = j["block"]
        params = j["params"]
        bounds = j["bounds"]
        prop = j["property"]
        base_depth = j["baseline_sby_depth"]
        job_id = f"{block}__{param_tag(params)}__{prop}__smtbmc__scaling_strengthened"
        out_path = args.results_dir / f"{job_id}.json"
        inv_spec = rs.invariant_spec_for_job(block, params, prop)

        if out_path.exists() and not args.force:
            rec = json.loads(out_path.read_text())
            print(
                f"[{idx}/{len(jobs)}] SKIP {job_id} -> k1={rec['k1']['status']}, d{base_depth}={rec['baseline_depth']['status']}",
                flush=True,
            )
        else:
            sby_k1 = rs.generate_strengthened_sby(
                block, params, bounds, prop, args.smt_solver, 1, args.rtl_root, inv_spec
            )
            dir_k1 = args.runs_dir / f"{job_id}__k1"
            st1, mem1, dep1, raw1, rc1, el1, tail1 = rs.run_sby_job(dir_k1, sby_k1, args.timeout)
            if not args.keep_runs:
                shutil.rmtree(dir_k1, ignore_errors=True)

            sby_bd = rs.generate_strengthened_sby(
                block, params, bounds, prop, args.smt_solver, base_depth, args.rtl_root, inv_spec
            )
            dir_bd = args.runs_dir / f"{job_id}__k{base_depth}"
            stb, memb, depb, rawb, rcb, elb, tailb = rs.run_sby_job(dir_bd, sby_bd, args.timeout)
            if not args.keep_runs:
                shutil.rmtree(dir_bd, ignore_errors=True)

            rec = {
                "job_id": job_id,
                "ticket": "T-022",
                "strengthened": True,
                "scaling_probe": True,
                "config": {
                    "block": block,
                    "params": params,
                    "contract_bounds": bounds,
                    "property": prop,
                    "engine": "smtbmc",
                    "smt_solver": args.smt_solver,
                    "timeout_sec": args.timeout,
                    "baseline_sby_depth_formula": "max(20, LAT + 10)",
                    "baseline_sby_depth": base_depth,
                },
                "status": st1,
                "k1": {
                    "depth": 1,
                    "status": st1,
                    "time_sec": el1,
                    "memory_kb": mem1,
                    "depth_reached": dep1,
                    "sby_status_raw": raw1,
                    "sby_returncode": rc1,
                    "log_tail": tail1,
                },
                "baseline_depth": {
                    "depth": base_depth,
                    "status": stb,
                    "time_sec": elb,
                    "memory_kb": memb,
                    "depth_reached": depb,
                    "sby_status_raw": rawb,
                    "sby_returncode": rcb,
                    "log_tail": tailb,
                },
                "invariant_metrics": {
                    "invariant_file": str(inv_spec["inv_file"].relative_to(REPO_ROOT)).replace("\\", "/"),
                    "invariant_lines": inv_spec["invariant_lines"],
                    "assert_statements": inv_spec["assert_statements"],
                    "dut_internal_signals": inv_spec["dut_internal_signals"],
                    "monitor_internal_signals": inv_spec["monitor_internal_signals"],
                    "total_internal_signals": inv_spec["total_internal_signals"],
                    "param_dependent": inv_spec["param_dependent"],
                    "same_invariant_text": True,
                },
                "tool_versions": tool_versions,
                "machine": machine,
                "pinned_commits": pinned_commits,
                "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            }
            tmp_path = args.results_dir / f".{job_id}.json.tmp"
            tmp_path.write_text(json.dumps(rec, indent=2) + "\n")
            tmp_path.replace(out_path)
            print(
                f"[{idx}/{len(jobs)}] {job_id} -> k1={st1} ({el1:.2f}s, rss={mem1}KB), "
                f"d{base_depth}={stb} ({elb:.2f}s, rss={memb}KB)",
                flush=True,
            )

        s1 = rec["k1"]["status"]
        sb = rec["baseline_depth"]["status"]
        k1_counts[s1] = k1_counts.get(s1, 0) + 1
        bd_counts[sb] = bd_counts.get(sb, 0) + 1
        rows.append(
            {
                "job_id": job_id,
                "block": block,
                "params": params,
                "property": prop,
                "invariant_lines": rec["invariant_metrics"]["invariant_lines"],
                "param_dependent": rec["invariant_metrics"]["param_dependent"],
                "dut_internal_signals": rec["invariant_metrics"]["dut_internal_signals"],
                "k1_status": s1,
                "k1_time_sec": rec["k1"]["time_sec"],
                "k1_memory_kb": rec["k1"]["memory_kb"],
                "baseline_sby_depth": base_depth,
                "bd_status": sb,
                "bd_time_sec": rec["baseline_depth"]["time_sec"],
                "bd_memory_kb": rec["baseline_depth"]["memory_kb"],
            }
        )

    rs.check_metrics_write_guard(summary_path, args.overwrite_metrics)
    summary = {
        "ticket": "T-022",
        "total": len(rows),
        "timeout_sec": args.timeout,
        "k1_counts": k1_counts,
        "baseline_depth_counts": bd_counts,
        "jobs": rows,
    }
    tmp_summary = summary_path.parent / f".{summary_path.name}.tmp"
    tmp_summary.write_text(json.dumps(summary, indent=2) + "\n")
    tmp_summary.replace(summary_path)

    if args.runs_dir.exists() and not args.keep_runs and not any(args.runs_dir.iterdir()):
        args.runs_dir.rmdir()

    print(f"\nScaling summary: total={len(rows)}, k1_counts={k1_counts}, bd_counts={bd_counts}")
    print(f"Wrote scaling summary to {summary_path}")


if __name__ == "__main__":
    main()
