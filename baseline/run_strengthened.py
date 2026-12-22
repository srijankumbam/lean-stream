#!/usr/bin/env python3
"""
Strengthened k-induction runner for T-014 (WP6 / RQ2-RQ3).

Re-runs the T-011 smtbmc INDUCTION_FAILED (and optionally smtbmc TIMEOUT) jobs
with hand-written strengthening invariants from `baseline/invariants/*_inv.sv`,
bound to internal DUT and monitor state via Yosys `flatten; [memory_map;] connect -set`.

Writes new result JSONs `<job_id>__strengthened.json` into `--results-dir`, and a
summary `invariant_metrics.json` into the sibling directory `<results-dir>_metrics/`
(or `--metrics-out`), guarded against silent overwrites unless `--overwrite-metrics`
is passed. The summary is kept out of `--results-dir` because this script and
`sweep.py --summary` read every `*.json` there as a job record (V-004 T22-1). It
never writes unconditionally into `baseline/invariants/`, and runs without modifying
`baseline/wrappers/*`, `baseline/sweep.py`, or any T-011 result file.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "baseline") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "baseline"))

import sweep as base_sweep  # noqa: E402

INVARIANTS_DIR = REPO_ROOT / "baseline" / "invariants"
DEFAULT_RUNS_DIR = REPO_ROOT / "baseline" / "runs_strengthened"


def maybe_reexec_in_wsl() -> None:
    if sys.platform != "win32":
        return
    wsl_script = base_sweep.win_to_wsl_path(str(Path(__file__).resolve()))
    wsl_cwd = base_sweep.win_to_wsl_path(str(REPO_ROOT))
    args = []
    i = 1
    while i < len(sys.argv):
        arg = sys.argv[i]
        if arg in ("--rtl-root", "--results-dir", "--runs-dir", "--metrics-out") and i + 1 < len(sys.argv):
            args.append(arg)
            args.append(base_sweep.win_to_wsl_path(sys.argv[i + 1]))
            i += 2
            continue
        if re.match(r"^[A-Za-z]:[\\/]", arg):
            args.append(base_sweep.win_to_wsl_path(arg))
        else:
            args.append(arg)
        i += 1
    cmd_str = (
        "export PATH=$HOME/tools/oss-cad-suite/bin:$PATH; "
        f"cd {shlex.quote(wsl_cwd)} && exec python3 {shlex.quote(wsl_script)} "
        + " ".join(shlex.quote(a) for a in args)
    )
    proc = subprocess.run(["wsl", "-d", "Ubuntu", "-e", "bash", "-lc", cmd_str])
    sys.exit(proc.returncode)


def invariant_spec_for_job(
    block: str,
    params: dict[str, int],
    prop: str,
) -> dict[str, Any]:
    """Return invariant file, top module, Yosys connect list, memory_map flag, and cost metrics."""
    dw = params.get("DW", params.get("DATA_WIDTH", 8))

    if block == "skidbuffer":
        outreg = params.get("OPT_OUTREG", 1)
        inv_file = INVARIANTS_DIR / "skidbuffer_inv.sv"
        top_mod = "skidbuffer_inv"
        connects: list[str] = []
        dut_sigs: list[str] = []
        mon_sigs: list[str] = []
        if prop == "accept":
            mon_sigs = ["acc_cnt"]
            connects.append(r"connect -set \inv_acc_cnt \prop.acc_cnt")
            if outreg:
                dut_sigs = ["dut.LOGIC.r_valid", "dut.LOGIC.REG_OUTPUT.ro_valid"]
                connects.append(r"connect -set \inv_r_valid \prop.dut.LOGIC.r_valid")
                connects.append(r"connect -set \inv_ro_valid \prop.dut.LOGIC.REG_OUTPUT.ro_valid")
                inv_lines = 2
                assert_stmts = 2
            else:
                inv_lines = 1
                assert_stmts = 1
        elif prop == "latency":
            dut_sigs = ["dut.LOGIC.r_valid"] + (["dut.LOGIC.REG_OUTPUT.ro_valid"] if outreg else [])
            mon_sigs = ["occ", "tr_state", "tr_pos", "lat_cnt"]
            connects += [
                r"connect -set \inv_r_valid \prop.dut.LOGIC.r_valid",
                r"connect -set \inv_ro_valid \prop.dut.LOGIC.REG_OUTPUT.ro_valid" if outreg else r"connect -set \inv_ro_valid 1'b0",
                r"connect -set \inv_occ \prop.occ",
                r"connect -set \inv_tr_state \prop.tr_state",
                r"connect -set \inv_tr_pos \prop.tr_pos",
                r"connect -set \inv_lat_cnt \prop.lat_cnt",
            ]
            inv_lines = 7 if outreg else 6
            assert_stmts = 5 if outreg else 4
        elif prop == "safety":
            dut_sigs = ["dut.LOGIC.r_valid", "dut.LOGIC.r_data"] + (["dut.LOGIC.REG_OUTPUT.ro_valid"] if outreg else [])
            mon_sigs = ["occ", "tr_state", "tr_pos", "magic_val"]
            connects += [
                r"connect -set \inv_r_valid \prop.dut.LOGIC.r_valid",
                r"connect -set \inv_ro_valid \prop.dut.LOGIC.REG_OUTPUT.ro_valid" if outreg else r"connect -set \inv_ro_valid 1'b0",
                r"connect -set \inv_r_data \prop.dut.LOGIC.r_data",
                r"connect -set \inv_occ \prop.occ",
                r"connect -set \inv_tr_state \prop.tr_state",
                r"connect -set \inv_tr_pos \prop.tr_pos",
                r"connect -set \inv_magic_val \prop.magic_val",
            ]
            inv_lines = 6 if outreg else 4
            assert_stmts = 6 if outreg else 4
        else:
            raise ValueError(f"Unsupported property {prop} for {block}")
        return {
            "inv_file": inv_file,
            "top_mod": top_mod,
            "connects": connects,
            "needs_memory_map": False,
            "invariant_lines": inv_lines,
            "assert_statements": assert_stmts,
            "dut_internal_signals": len(dut_sigs),
            "monitor_internal_signals": len(mon_sigs),
            "total_internal_signals": len(dut_sigs) + len(mon_sigs),
            "dut_signal_names": dut_sigs,
            "monitor_signal_names": mon_sigs,
            "param_dependent": False,
        }

    if block == "axis_register":
        rt = params["REG_TYPE"]
        inv_file = INVARIANTS_DIR / "axis_register_inv.sv"
        top_mod = "axis_register_inv"
        connects = []
        dut_sigs = []
        mon_sigs = []
        if prop == "accept":
            mon_sigs = ["acc_cnt"]
            connects.append(r"connect -set \inv_acc_cnt \prop.acc_cnt")
            if rt > 1:
                dut_sigs = ["dut.genblk1.temp_m_axis_tvalid_reg"]
                connects.append(r"connect -set \inv_temp_valid \prop.dut.genblk1.temp_m_axis_tvalid_reg")
            inv_lines = 3
            assert_stmts = 3
        elif prop == "latency":
            mon_sigs = ["occ", "tr_state", "tr_pos", "lat_cnt"]
            connects += [
                r"connect -set \inv_occ \prop.occ",
                r"connect -set \inv_tr_state \prop.tr_state",
                r"connect -set \inv_tr_pos \prop.tr_pos",
                r"connect -set \inv_lat_cnt \prop.lat_cnt",
            ]
            if rt > 1:
                dut_sigs = ["dut.genblk1.temp_m_axis_tvalid_reg"]
                connects.append(r"connect -set \inv_temp_valid \prop.dut.genblk1.temp_m_axis_tvalid_reg")
                inv_lines = 8
                assert_stmts = 6
            else:
                inv_lines = 7
                assert_stmts = 5
        elif prop == "safety":
            mon_sigs = ["occ", "tr_state", "tr_pos", "magic_val"]
            connects += [
                r"connect -set \inv_occ \prop.occ",
                r"connect -set \inv_tr_state \prop.tr_state",
                r"connect -set \inv_tr_pos \prop.tr_pos",
                r"connect -set \inv_magic_val \prop.magic_val",
            ]
            if rt > 1:
                dut_sigs = ["dut.genblk1.temp_m_axis_tvalid_reg", "dut.genblk1.temp_m_axis_tdata_reg"]
                connects.append(r"connect -set \inv_temp_valid \prop.dut.genblk1.temp_m_axis_tvalid_reg")
                connects.append(r"connect -set \inv_temp_data \prop.dut.genblk1.temp_m_axis_tdata_reg")
                inv_lines = 7
                assert_stmts = 7
            else:
                inv_lines = 5
                assert_stmts = 5
        else:
            raise ValueError(f"Unsupported property {prop} for {block}")
        return {
            "inv_file": inv_file,
            "top_mod": top_mod,
            "connects": connects,
            "needs_memory_map": False,
            "invariant_lines": inv_lines,
            "assert_statements": assert_stmts,
            "dut_internal_signals": len(dut_sigs),
            "monitor_internal_signals": len(mon_sigs),
            "total_internal_signals": len(dut_sigs) + len(mon_sigs),
            "dut_signal_names": dut_sigs,
            "monitor_signal_names": mon_sigs,
            "param_dependent": False,
        }

    if block == "axis_pipeline_register":
        rt = params["REG_TYPE"]
        length = params["LENGTH"]
        inv_file = INVARIANTS_DIR / "axis_pipeline_register_inv.sv"
        top_mod = "axis_pipeline_register_inv"
        connects = []
        dut_sigs = []
        for i in range(length):
            if rt == 1:
                r_wire = rf"\prop.dut.pipe_reg[{i}].reg_inst.genblk1.genblk1.s_axis_tready_reg"
                v_wire = rf"\prop.dut.pipe_reg[{i}].reg_inst.genblk1.genblk1.m_axis_tvalid_reg"
                d_wire = rf"\prop.dut.pipe_reg[{i}].reg_inst.genblk1.genblk1.m_axis_tdata_reg"
            else:
                r_wire = rf"\prop.dut.pipe_reg[{i}].reg_inst.genblk1.s_axis_tready_reg"
                v_wire = rf"\prop.dut.pipe_reg[{i}].reg_inst.genblk1.m_axis_tvalid_reg"
                d_wire = rf"\prop.dut.pipe_reg[{i}].reg_inst.genblk1.m_axis_tdata_reg"
                tv_wire = rf"\prop.dut.pipe_reg[{i}].reg_inst.genblk1.temp_m_axis_tvalid_reg"
                td_wire = rf"\prop.dut.pipe_reg[{i}].reg_inst.genblk1.temp_m_axis_tdata_reg"
                connects.append(f"connect -set \\inv_stg_temp_valid[{i}] {tv_wire}")
                dut_sigs.append(tv_wire.removeprefix(r"\prop."))
                if prop == "safety":
                    connects.append(f"connect -set \\inv_stg_temp_data[{i*dw + dw - 1}:{i*dw}] {td_wire}")
                    dut_sigs.append(td_wire.removeprefix(r"\prop."))
            connects.append(f"connect -set \\inv_stg_ready[{i}] {r_wire}")
            connects.append(f"connect -set \\inv_stg_valid[{i}] {v_wire}")
            dut_sigs.append(r_wire.removeprefix(r"\prop."))
            dut_sigs.append(v_wire.removeprefix(r"\prop."))
            if prop == "safety":
                connects.append(f"connect -set \\inv_stg_data[{i*dw + dw - 1}:{i*dw}] {d_wire}")
                dut_sigs.append(d_wire.removeprefix(r"\prop."))
        if prop == "accept":
            mon_sigs = ["acc_cnt"]
            connects.append(r"connect -set \inv_acc_cnt \prop.acc_cnt")
            inv_lines = 12
            assert_stmts = 4
        elif prop == "latency":
            mon_sigs = ["occ", "tr_state", "tr_pos", "lat_cnt"]
            connects += [
                r"connect -set \inv_occ \prop.occ",
                r"connect -set \inv_tr_state \prop.tr_state",
                r"connect -set \inv_tr_pos \prop.tr_pos",
                r"connect -set \inv_lat_cnt \prop.lat_cnt",
            ]
            inv_lines = 39 if rt == 1 else 40
            assert_stmts = 8
        elif prop == "safety":
            mon_sigs = ["occ", "tr_state", "tr_pos", "magic_val"]
            connects += [
                r"connect -set \inv_occ \prop.occ",
                r"connect -set \inv_tr_state \prop.tr_state",
                r"connect -set \inv_tr_pos \prop.tr_pos",
                r"connect -set \inv_magic_val \prop.magic_val",
            ]
            inv_lines = 14 if rt == 1 else 18
            assert_stmts = 5 if rt == 1 else 7
        else:
            raise ValueError(f"Unsupported property {prop} for {block}")
        return {
            "inv_file": inv_file,
            "top_mod": top_mod,
            "connects": connects,
            "needs_memory_map": False,
            "invariant_lines": inv_lines,
            "assert_statements": assert_stmts,
            "dut_internal_signals": len(dut_sigs),
            "monitor_internal_signals": len(mon_sigs),
            "total_internal_signals": len(dut_sigs) + len(mon_sigs),
            "dut_signal_names": dut_sigs,
            "monitor_signal_names": mon_sigs,
            "param_dependent": True,
        }

    if block == "axis_srl_fifo":
        depth = params["DEPTH"]
        inv_file = INVARIANTS_DIR / "axis_srl_fifo_inv.sv"
        top_mod = "axis_srl_fifo_inv"
        dut_sigs = ["dut.ptr_reg", "dut.full_reg", "dut.empty_reg"]
        connects = [
            r"connect -set \inv_ptr_reg \prop.dut.ptr_reg",
            r"connect -set \inv_full_reg \prop.dut.full_reg",
            r"connect -set \inv_empty_reg \prop.dut.empty_reg",
        ]
        if prop == "out_stable":
            mon_sigs = ["prev_out_stall", "prev_out_data"]
            connects += [
                r"connect -set \inv_prev_out_stall \prop.prev_out_stall",
                r"connect -set \inv_prev_out_data \prop.prev_out_data",
            ]
            inv_lines = 7
            assert_stmts = 5
            param_dep = False
        elif prop == "accept":
            mon_sigs = ["acc_cnt"]
            connects.append(r"connect -set \inv_acc_cnt \prop.acc_cnt")
            inv_lines = 4
            assert_stmts = 4
            param_dep = False
        elif prop == "latency":
            mon_sigs = ["occ", "tr_state", "tr_pos", "lat_cnt"]
            connects += [
                r"connect -set \inv_occ \prop.occ",
                r"connect -set \inv_tr_state \prop.tr_state",
                r"connect -set \inv_tr_pos \prop.tr_pos",
                r"connect -set \inv_lat_cnt \prop.lat_cnt",
            ]
            inv_lines = 10
            assert_stmts = 8
            param_dep = False
        elif prop == "safety":
            mon_sigs = ["occ", "tr_state", "tr_pos", "magic_val"]
            connects += [
                r"connect -set \inv_occ \prop.occ",
                r"connect -set \inv_tr_state \prop.tr_state",
                r"connect -set \inv_tr_pos \prop.tr_pos",
                r"connect -set \inv_magic_val \prop.magic_val",
            ]
            for j in range(depth):
                dut_sigs.append(f"dut.data_reg[{j}]")
                connects.append(f"connect -set \\inv_data_reg[{j*dw + dw - 1}:{j*dw}] \\prop.dut.data_reg[{j}]")
            inv_lines = 12
            assert_stmts = 7
            param_dep = True
        else:
            raise ValueError(f"Unsupported property {prop} for {block}")
        return {
            "inv_file": inv_file,
            "top_mod": top_mod,
            "connects": connects,
            "needs_memory_map": False,
            "invariant_lines": inv_lines,
            "assert_statements": assert_stmts,
            "dut_internal_signals": len(dut_sigs),
            "monitor_internal_signals": len(mon_sigs),
            "total_internal_signals": len(dut_sigs) + len(mon_sigs),
            "dut_signal_names": dut_sigs,
            "monitor_signal_names": mon_sigs,
            "param_dependent": param_dep,
        }

    if block == "axis_fifo":
        depth = params["DEPTH"]
        inv_file = INVARIANTS_DIR / "axis_fifo_inv.sv"
        top_mod = "axis_fifo_inv"
        dut_sigs = ["dut.wr_ptr_reg", "dut.wr_ptr_commit_reg", "dut.rd_ptr_reg"]
        connects = [
            r"connect -set \inv_wr_ptr \prop.dut.wr_ptr_reg",
            r"connect -set \inv_wr_ptr_commit \prop.dut.wr_ptr_commit_reg",
            r"connect -set \inv_rd_ptr \prop.dut.rd_ptr_reg",
        ]
        if prop == "accept":
            mon_sigs = ["acc_cnt"]
            connects.append(r"connect -set \inv_acc_cnt \prop.acc_cnt")
            inv_lines = 3
            assert_stmts = 3
            param_dep = False
            needs_mem = False
        elif prop == "latency":
            dut_sigs.append("dut.m_axis_tvalid_pipe_reg")
            mon_sigs = ["occ", "tr_state", "tr_pos", "lat_cnt"]
            connects += [
                r"connect -set \inv_pipe_valid \prop.dut.m_axis_tvalid_pipe_reg",
                r"connect -set \inv_occ \prop.occ",
                r"connect -set \inv_tr_state \prop.tr_state",
                r"connect -set \inv_tr_pos \prop.tr_pos",
                r"connect -set \inv_lat_cnt \prop.lat_cnt",
            ]
            inv_lines = 16
            assert_stmts = 7
            param_dep = False
            needs_mem = False
        elif prop == "safety":
            dut_sigs += [
                "dut.m_axis_tvalid_pipe_reg",
                "dut.m_axis_pipe_reg[0]",
                "dut.m_axis_pipe_reg[1]",
            ]
            mon_sigs = ["occ", "tr_state", "tr_pos", "magic_val"]
            connects += [
                r"connect -set \inv_pipe_valid \prop.dut.m_axis_tvalid_pipe_reg",
                rf"connect -set \inv_pipe_data[{dw-1}:0] \prop.dut.m_axis_pipe_reg[0][{dw-1}:0]",
                rf"connect -set \inv_pipe_data[{2*dw-1}:{dw}] \prop.dut.m_axis_pipe_reg[1][{dw-1}:0]",
                r"connect -set \inv_occ \prop.occ",
                r"connect -set \inv_tr_state \prop.tr_state",
                r"connect -set \inv_tr_pos \prop.tr_pos",
                r"connect -set \inv_magic_val \prop.magic_val",
            ]
            for k in range(depth):
                dut_sigs.append(f"dut.mem[{k}]")
                connects.append(f"connect -set \\inv_mem_flat[{k*dw + dw - 1}:{k*dw}] \\prop.dut.mem[{k}][{dw-1}:0]")
            inv_lines = 18
            assert_stmts = 8
            param_dep = True
            needs_mem = True
        else:
            raise ValueError(f"Unsupported property {prop} for {block}")
        return {
            "inv_file": inv_file,
            "top_mod": top_mod,
            "connects": connects,
            "needs_memory_map": needs_mem,
            "invariant_lines": inv_lines,
            "assert_statements": assert_stmts,
            "dut_internal_signals": len(dut_sigs),
            "monitor_internal_signals": len(mon_sigs),
            "total_internal_signals": len(dut_sigs) + len(mon_sigs),
            "dut_signal_names": dut_sigs,
            "monitor_signal_names": mon_sigs,
            "param_dependent": param_dep,
        }

    raise ValueError(f"Unknown block: {block}")


def generate_strengthened_sby(
    block: str,
    params: dict[str, int],
    bounds: dict[str, int],
    prop: str,
    smt_solver: str,
    sby_depth: int,
    rtl_root: Path,
    inv_spec: dict[str, Any],
) -> str:
    rtl_sources, wrapper_path, _ = base_sweep.rtl_files_for_block(block, rtl_root)
    prop_macro = base_sweep.PROP_MACROS[prop]
    top_mod = inv_spec["top_mod"]
    inv_file = inv_spec["inv_file"]

    chparams = [f"-set {k} {v}" for k, v in params.items()]
    chparams.extend([f"-set CAP {bounds['cap']}", f"-set LAT {bounds['lat']}", f"-set ACC {bounds['acc']}"])
    chparam_line = "chparam " + " ".join(chparams) + f" {top_mod}"

    script_lines = []
    for src in rtl_sources:
        script_lines.append(f"read_verilog -sv {src}")
    script_lines.append(f"read_verilog -sv -formal -D{prop_macro} {wrapper_path}")
    script_lines.append(f"read_verilog -sv -formal -D{prop_macro} {inv_file}")
    script_lines.append(chparam_line)
    script_lines.append(f"prep -top {top_mod}")
    script_lines.append("flatten")
    if inv_spec["needs_memory_map"]:
        script_lines.append("memory_map")
    script_lines.extend(inv_spec["connects"])

    return (
        "[options]\n"
        "mode prove\n"
        f"depth {sby_depth}\n"
        "\n"
        "[engines]\n"
        f"smtbmc {smt_solver}\n"
        "\n"
        "[script]\n"
        + "\n".join(script_lines)
        + "\n"
    )


def run_sby_job(
    job_dir: Path,
    sby_text: str,
    timeout_sec: int,
) -> tuple[str, int | None, int | None, str | None, int | None, float, str]:
    if job_dir.exists():
        shutil.rmtree(job_dir, ignore_errors=True)
    job_dir.mkdir(parents=True, exist_ok=True)
    sby_file = job_dir / "job.sby"
    workdir = job_dir / "work"
    time_log = job_dir / "time.log"
    sby_file.write_text(sby_text)

    cmd = [
        "/usr/bin/time",
        "-v",
        "-o",
        str(time_log),
        "timeout",
        "-k",
        "3",
        str(timeout_sec),
        "sby",
        "-f",
        "-d",
        str(workdir),
        str(sby_file),
    ]

    t0 = time.monotonic()
    timed_out = False
    stdout_text = ""
    returncode: int | None = None
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        start_new_session=True,
    )
    pgid = os.getpgid(proc.pid)
    try:
        stdout_text, _ = proc.communicate(timeout=timeout_sec + 8)
        returncode = proc.returncode
        if returncode == 124:
            timed_out = True
    except subprocess.TimeoutExpired:
        timed_out = True
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        stdout_text, _ = proc.communicate()
        returncode = proc.returncode
    finally:
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    elapsed_sec = round(time.monotonic() - t0, 3)
    memory_kb = base_sweep.parse_max_rss_kb(time_log)
    status, _, depth_reached, sby_status_raw = base_sweep.parse_engine_details("smtbmc", workdir, stdout_text)
    if timed_out:
        status = "TIMEOUT"
    log_tail = "\n".join(stdout_text.strip().splitlines()[-15:]) if stdout_text.strip() else ""
    return status, memory_kb, depth_reached, sby_status_raw, returncode, elapsed_sec, log_tail


# Blocks with hand-written strengthening invariants in baseline/invariants/ (T-014).
# The T-017 blocks (axis_adapter, axis_arb_mux, bsg_ready_to_credit_flow_converter,
# parser_top) have none; their smtbmc jobs are reported unstrengthened.
INVARIANT_BLOCKS = ("skidbuffer", "axis_register", "axis_pipeline_register", "axis_srl_fifo", "axis_fifo")


def load_target_baseline_jobs(results_dir: Path, include_timeouts: bool) -> list[dict[str, Any]]:
    targets = []
    skipped: dict[str, int] = {}
    allowed_statuses = {"INDUCTION_FAILED", "TIMEOUT"} if include_timeouts else {"INDUCTION_FAILED"}
    for p in sorted(results_dir.glob("*.json")):
        if p.name.endswith("__strengthened.json"):
            continue
        data = json.loads(p.read_text())
        if data.get("superseded"):
            continue
        if data["config"]["engine"] == "smtbmc" and data["status"] in allowed_statuses:
            block = data["config"]["block"]
            if block not in INVARIANT_BLOCKS:
                skipped[block] = skipped.get(block, 0) + 1
                continue
            targets.append(data)
    if skipped:
        print(f"Skipping smtbmc jobs of blocks without strengthening invariants: {skipped}")
    return targets


def compute_unique_summary(metrics_rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Summarize per-variant invariant line counts, deduplicated and per job (both secondary views)."""
    by_bvp: dict[tuple[str, str, str], dict[str, Any]] = {}
    by_bpl: dict[tuple[str, str, int], dict[str, Any]] = {}
    per_job_sum_all = 0
    per_job_sum_inf = 0
    per_job_sum_timeout = 0
    inf_jobs = 0
    timeout_jobs = 0

    for row in metrics_rows:
        b = row["block"]
        p = row["params"]
        prop = row["property"]
        lines = int(row["invariant_lines"])
        per_job_sum_all += lines
        if row.get("baseline_status") == "INDUCTION_FAILED":
            per_job_sum_inf += lines
            inf_jobs += 1
        elif row.get("baseline_status") == "TIMEOUT":
            per_job_sum_timeout += lines
            timeout_jobs += 1

        if b == "skidbuffer":
            variant = f"OPT_OUTREG={p['OPT_OUTREG']}"
        elif b in ("axis_register", "axis_pipeline_register"):
            variant = f"REG_TYPE={p['REG_TYPE']}"
        else:
            variant = "all"

        k_bvp = (b, variant, prop)
        if k_bvp not in by_bvp:
            by_bvp[k_bvp] = {
                "block": b,
                "variant": variant,
                "property": prop,
                "invariant_lines": lines,
                "assert_statements": int(row["assert_statements"]),
                "param_dependent": bool(row["param_dependent"]),
                "jobs_reusing": 1,
            }
        else:
            by_bvp[k_bvp]["jobs_reusing"] += 1

        k_bpl = (b, prop, lines)
        if k_bpl not in by_bpl:
            by_bpl[k_bpl] = {
                "block": b,
                "property": prop,
                "invariant_lines": lines,
                "jobs_reusing": 1,
            }
        else:
            by_bpl[k_bpl]["jobs_reusing"] += 1

    return {
        "unique_block_variant_prop_cases": len(by_bvp),
        "unique_block_variant_prop_lines": sum(v["invariant_lines"] for v in by_bvp.values()),
        "unique_block_prop_lines_cases": len(by_bpl),
        "unique_block_prop_lines": sum(v["invariant_lines"] for v in by_bpl.values()),
        "per_job_sum_induction_failed_jobs": inf_jobs,
        "per_job_sum_induction_failed_lines": per_job_sum_inf,
        "per_job_sum_timeout_jobs": timeout_jobs,
        "per_job_sum_timeout_lines": per_job_sum_timeout,
        "per_job_sum_all_lines": per_job_sum_all,
        "note": (
            "unique_* fields deduplicate the per-variant active-line counts across parameter points; "
            "they are not text written once (shared text is counted per variant). The primary "
            "written-once cost is measured on the *_inv.sv sources (README cost summary). "
            "per_job_sum_* counts reused invariant text once per job (secondary view)."
        ),
    }


def resolve_metrics_path(results_dir: Path, metrics_out: Path | None) -> Path:
    """Default metrics output to `<results-dir>_metrics/invariant_metrics.json`.

    Never inside `results_dir` (whose `*.json` files are read as job records by this
    script and by `sweep.py --summary`), and never baseline/invariants/.
    """
    if metrics_out is not None:
        return metrics_out
    return results_dir.parent / f"{results_dir.name}_metrics" / "invariant_metrics.json"


def check_metrics_write_guard(summary_path: Path, overwrite_metrics: bool) -> None:
    """Refuse to silently overwrite an existing metrics table."""
    if summary_path.exists() and not overwrite_metrics:
        print(
            f"ERROR: Refusing to overwrite existing metrics file: {summary_path}\n"
            "Pass --metrics-out <new_path> to write elsewhere, or --overwrite-metrics to replace it explicitly.",
            file=sys.stderr,
        )
        sys.exit(2)


def main() -> None:
    maybe_reexec_in_wsl()

    parser = argparse.ArgumentParser(description="lean-stream T-014 strengthened k-induction sweep")
    parser.add_argument("--rtl-root", type=Path, default=Path("/mnt/c/dev/scratch/rtl"))
    parser.add_argument("--results-dir", type=Path, default=base_sweep.DEFAULT_RESULTS_DIR)
    parser.add_argument("--runs-dir", type=Path, default=DEFAULT_RUNS_DIR)
    parser.add_argument(
        "--metrics-out",
        type=Path,
        default=None,
        help="Path for summary metrics JSON (default: <results-dir>_metrics/invariant_metrics.json, outside the results dir; never baseline/invariants/ by default)",
    )
    parser.add_argument(
        "--overwrite-metrics",
        action="store_true",
        help="Allow overwriting an existing metrics JSON file at --metrics-out / default path",
    )
    parser.add_argument("--smt-solver", default="bitwuzla", choices=("bitwuzla", "boolector", "z3"))
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--depth", type=int, default=1, help="K-induction depth (default 1 = minimal 1-induction)")
    parser.add_argument("--check-depth-20", action="store_true", help="Also run the exact same invariant text at baseline sby_depth (e.g. 20) to verify cross-depth portability")
    parser.add_argument("--include-timeouts", action="store_true", help="Also run the 6 T-011 smtbmc TIMEOUT jobs with invariants")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--keep-runs", action="store_true")
    args = parser.parse_args()

    summary_path = resolve_metrics_path(args.results_dir, args.metrics_out)
    check_metrics_write_guard(summary_path, args.overwrite_metrics)

    targets = load_target_baseline_jobs(args.results_dir, include_timeouts=args.include_timeouts)
    tool_versions = base_sweep.collect_tool_versions()
    machine = base_sweep.collect_machine_info()
    pinned_commits = base_sweep.collect_pinned_commits(args.rtl_root)

    print(f"Strengthened sweep: {len(targets)} jobs (depth={args.depth}, timeout={args.timeout}s, check_depth_20={args.check_depth_20})")

    metrics_rows: list[dict[str, Any]] = []
    counts: dict[str, int] = {}

    for idx, base_rec in enumerate(targets, 1):
        cfg = base_rec["config"]
        block = cfg["block"]
        params = cfg["params"]
        bounds = cfg["contract_bounds"]
        prop = cfg["property"]
        job_id = base_rec["job_id"]
        out_path = args.results_dir / f"{job_id}__strengthened.json"

        inv_spec = invariant_spec_for_job(block, params, prop)

        if out_path.exists() and not args.force:
            rec = json.loads(out_path.read_text())
            print(f"[{idx}/{len(targets)}] SKIP (exists) {job_id}__strengthened -> {rec['status']}", flush=True)
        else:
            sby_text = generate_strengthened_sby(
                block, params, bounds, prop, args.smt_solver, args.depth, args.rtl_root, inv_spec
            )
            job_dir = args.runs_dir / f"{job_id}__k{args.depth}"
            status, mem_kb, dep_reached, raw_st, rc, elapsed, log_tail = run_sby_job(job_dir, sby_text, args.timeout)
            if not args.keep_runs:
                shutil.rmtree(job_dir, ignore_errors=True)

            d20_info: dict[str, Any] | None = None
            if args.check_depth_20:
                base_depth = cfg["sby_depth"]
                sby_d20 = generate_strengthened_sby(
                    block, params, bounds, prop, args.smt_solver, base_depth, args.rtl_root, inv_spec
                )
                d20_dir = args.runs_dir / f"{job_id}__k{base_depth}"
                st20, mem20, dep20, _, _, el20, _ = run_sby_job(d20_dir, sby_d20, args.timeout)
                if not args.keep_runs:
                    shutil.rmtree(d20_dir, ignore_errors=True)
                d20_info = {
                    "depth": base_depth,
                    "status": st20,
                    "time_sec": el20,
                    "memory_kb": mem20,
                    "depth_reached": dep20,
                    "same_invariant_text": True,
                }

            rec = {
                "job_id": f"{job_id}__strengthened",
                "baseline_job_id": job_id,
                "baseline_status": base_rec["status"],
                "strengthened": True,
                "config": {
                    **cfg,
                    "sby_depth": args.depth,
                    "baseline_sby_depth": cfg["sby_depth"],
                    "timeout_sec": args.timeout,
                },
                "status": status,
                "time_sec": elapsed,
                "memory_kb": mem_kb,
                "depth_reached": dep_reached,
                "k_needed": args.depth if status == "PASS" else None,
                "strengthening_invariants_needed": False if status == "PASS" else True,
                "strengthening_invariants_used": True,
                "invariant_metrics": {
                    "invariant_file": str(inv_spec["inv_file"].relative_to(REPO_ROOT)).replace("\\", "/"),
                    "invariant_lines": inv_spec["invariant_lines"],
                    "assert_statements": inv_spec["assert_statements"],
                    "dut_internal_signals": inv_spec["dut_internal_signals"],
                    "monitor_internal_signals": inv_spec["monitor_internal_signals"],
                    "total_internal_signals": inv_spec["total_internal_signals"],
                    "dut_signal_names": inv_spec["dut_signal_names"],
                    "monitor_signal_names": inv_spec["monitor_signal_names"],
                    "param_dependent": inv_spec["param_dependent"],
                    "same_text_across_depths": d20_info,
                },
                "sby_status_raw": raw_st,
                "sby_returncode": rc,
                "tool_versions": tool_versions,
                "machine": machine,
                "pinned_commits": pinned_commits,
                "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "log_tail": log_tail,
            }
            tmp_path = args.results_dir / f".{job_id}__strengthened.json.tmp"
            tmp_path.write_text(json.dumps(rec, indent=2) + "\n")
            tmp_path.replace(out_path)

            d20_msg = f", d20={d20_info['status']} ({d20_info['time_sec']:.2f}s)" if d20_info else ""
            print(
                f"[{idx}/{len(targets)}] {job_id} ({base_rec['status']}) -> {status} "
                f"(k={args.depth}, {elapsed:.2f}s, rss={mem_kb}KB{d20_msg})",
                flush=True,
            )

        st = rec["status"]
        counts[st] = counts.get(st, 0) + 1
        metrics_rows.append(
            {
                "baseline_job_id": job_id,
                "baseline_status": rec["baseline_status"],
                "block": block,
                "params": params,
                "property": prop,
                "status": st,
                "k_needed": rec.get("k_needed"),
                "time_sec": rec["time_sec"],
                "memory_kb": rec["memory_kb"],
                **rec["invariant_metrics"],
            }
        )

    check_metrics_write_guard(summary_path, args.overwrite_metrics)
    summary_path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "total": len(metrics_rows),
        "counts": counts,
        "unique_summary": compute_unique_summary(metrics_rows),
        "jobs": metrics_rows,
    }
    tmp_summary = summary_path.parent / f".{summary_path.name}.tmp"
    tmp_summary.write_text(json.dumps(payload, indent=2) + "\n")
    tmp_summary.replace(summary_path)
    if args.runs_dir.exists() and not args.keep_runs and not any(args.runs_dir.iterdir()):
        args.runs_dir.rmdir()
    print(f"\nStrengthened summary: total={len(metrics_rows)}, counts={counts}")
    print(f"Wrote metrics table to {summary_path}")


if __name__ == "__main__":
    main()
