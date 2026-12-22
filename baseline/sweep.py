#!/usr/bin/env python3
"""
Model-checking baseline sweep runner for lean-stream (WP6, RQ2).

Runs SymbiYosys (smtbmc k-induction, abc pdr, aiger rIC3) across pre-registered
streaming RTL blocks, parameter points, and Lean-mirrored contract properties.
Each job writes one JSON file in eval/results/baseline/ and is skipped on rerun
if that JSON already exists (resumable).

Note on Windows: automatically re-executes inside WSL Ubuntu so that SBY,
Yosys, rIC3, GNU time, and process-group timeouts run natively in Linux.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_RESULTS_DIR = REPO_ROOT / "eval" / "results" / "baseline"
DEFAULT_RUNS_DIR = REPO_ROOT / "baseline" / "runs"
WRAPPERS_DIR = REPO_ROOT / "baseline" / "wrappers"

PROPERTIES = (
    "safety",
    "out_stable",
    "latency",
    "accept",
    "bounded_wait",
    "credit_safe",
    "credit_live",
)
PROP_MACROS = {
    "safety": "PROP_SAFETY",
    "out_stable": "PROP_OUT_STABLE",
    "latency": "PROP_LATENCY",
    "accept": "PROP_ACCEPT",
    "bounded_wait": "PROP_BOUNDED_WAIT",
    "credit_safe": "PROP_CREDIT_SAFE",
    "credit_live": "PROP_CREDIT_LIVE",
}
ENGINES = ("smtbmc", "abc_pdr", "ric3")


def properties_for_block(block: str) -> tuple[str, ...]:
    if block == "axis_arb_mux":
        return ("safety", "out_stable", "bounded_wait")
    if block == "bsg_ready_to_credit_flow_converter":
        return ("credit_safe", "credit_live")
    if block == "parser_top":
        return ("safety", "out_stable")
    return ("safety", "out_stable", "latency", "accept")


def win_to_wsl_path(p: str) -> str:
    """Convert a Windows path like C:\\dev\\foo to /mnt/c/dev/foo."""
    p_norm = p.replace("\\", "/")
    m = re.match(r"^([A-Za-z]):/(.*)$", p_norm)
    if m:
        return f"/mnt/{m.group(1).lower()}/{m.group(2)}"
    return p_norm


def maybe_reexec_in_wsl() -> None:
    """If invoked on Windows, re-exec this script inside WSL Ubuntu."""
    if sys.platform != "win32":
        oss_bin = Path.home() / "tools" / "oss-cad-suite" / "bin"
        if oss_bin.is_dir() and str(oss_bin) not in os.environ.get("PATH", "").split(os.pathsep):
            os.environ["PATH"] = f"{oss_bin}{os.pathsep}{os.environ.get('PATH', '')}"
        return
    wsl_script = win_to_wsl_path(str(Path(__file__).resolve()))
    wsl_cwd = win_to_wsl_path(str(REPO_ROOT))
    args = []
    i = 1
    while i < len(sys.argv):
        arg = sys.argv[i]
        if arg in ("--rtl-root", "--results-dir", "--runs-dir") and i + 1 < len(sys.argv):
            args.append(arg)
            args.append(win_to_wsl_path(sys.argv[i + 1]))
            i += 2
            continue
        if re.match(r"^[A-Za-z]:[\\/]", arg):
            args.append(win_to_wsl_path(arg))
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


@dataclass(frozen=True)
class PointSpec:
    block: str
    params: dict[str, int]
    cap: int | None
    lat: int | None
    acc: int | None
    wait_bound: int | None = None

    def param_tag(self) -> str:
        if not self.params:
            return "default"
        return "_".join(f"{k}{v}" for k, v in self.params.items())


def compute_bounds(block: str, params: dict[str, int]) -> tuple[int | None, int | None, int | None, int | None]:
    """Return exact tight (CAP, LAT, ACC, WAIT_BOUND) matching StreamLib v3 contracts."""
    if block == "skidbuffer":
        outreg = params.get("OPT_OUTREG", 1)
        return (2 if outreg else 1, 1 if outreg else 0, 1, None)
    if block == "axis_register":
        rt = params["REG_TYPE"]
        if rt == 0:
            return (0, 0, 0, None)
        if rt == 1:
            return (1, 1, 1, None)
        return (2, 1, 1, None)
    if block == "axis_pipeline_register":
        rt = params["REG_TYPE"]
        length = params["LENGTH"]
        if rt == 0:
            return (0, 0, 0, None)
        if rt == 1:
            lat = 1 if length <= 1 else 2 * (length - 1)
            return (length, lat, length, None)
        return (2 * length, 2 * length - 1, length, None)
    if block == "axis_srl_fifo":
        depth = params["DEPTH"]
        return (depth, 1 if depth <= 1 else depth - 1, 1, None)
    if block == "axis_fifo":
        depth = params["DEPTH"]
        ram_pipe = params.get("RAM_PIPELINE", 1)
        return (depth + ram_pipe + 1, depth + ram_pipe, 1, None)
    if block == "axis_arb_mux":
        s_count = params["S_COUNT"]
        max_pkt = params["MAX_PKT"]
        gap = params["GAP"]
        wait_bound = ((s_count - 1) * ((max_pkt - 1) * (gap + 1) + 1)) + 1
        return (s_count + 2, None, None, wait_bound)
    if block == "axis_adapter":
        s_dw = params["S_DATA_WIDTH"]
        m_dw = params["M_DATA_WIDTH"]
        s_ke = params.get("S_KEEP_ENABLE", 1 if s_dw > 8 else 0)
        m_ke = params.get("M_KEEP_ENABLE", 1 if m_dw > 8 else 0)
        s_lanes = ((s_dw + 7) // 8) if s_ke else 1
        m_lanes = ((m_dw + 7) // 8) if m_ke else 1
        if s_lanes == m_lanes:
            return (0, 0, 0, None)
        if m_lanes > s_lanes:
            return (2, 1, 1, None)
        seg_count = s_lanes // m_lanes
        return (seg_count + 1, seg_count, seg_count, None)
    if block == "bsg_ready_to_credit_flow_converter":
        return (None, None, None, None)
    if block == "parser_top":
        return (1, None, None, None)
    raise ValueError(f"Unknown block: {block}")


def make_point(block: str, params: dict[str, int]) -> PointSpec:
    cap, lat, acc, wait_bound = compute_bounds(block, params)
    return PointSpec(block=block, params=params, cap=cap, lat=lat, acc=acc, wait_bound=wait_bound)


def build_preset_points(preset: str) -> list[PointSpec]:
    points: list[PointSpec] = []
    if preset == "smoke":
        points.append(make_point("skidbuffer", {"DW": 8, "OPT_OUTREG": 1, "OPT_LOWPOWER": 0}))
        points.append(make_point("skidbuffer", {"DW": 8, "OPT_OUTREG": 0, "OPT_LOWPOWER": 0}))
        points.append(make_point("axis_register", {"DATA_WIDTH": 8, "REG_TYPE": 1}))
        points.append(make_point("axis_register", {"DATA_WIDTH": 8, "REG_TYPE": 2}))
        for d in (2, 4, 8):
            points.append(make_point("axis_srl_fifo", {"DATA_WIDTH": 8, "DEPTH": d}))
        for d in (2, 4, 8):
            points.append(make_point("axis_fifo", {"DATA_WIDTH": 8, "DEPTH": d, "RAM_PIPELINE": 1}))
        for rt in (2, 1):
            for length in (1, 2, 4):
                points.append(
                    make_point(
                        "axis_pipeline_register",
                        {"DATA_WIDTH": 8, "REG_TYPE": rt, "LENGTH": length},
                    )
                )
        # Remaining 4 pre-registered blocks (T-017)
        for s_cnt, max_pkt, gap in ((2, 2, 0), (2, 2, 1), (4, 2, 0)):
            points.append(
                make_point(
                    "axis_arb_mux",
                    {
                        "S_COUNT": s_cnt,
                        "DATA_WIDTH": 8,
                        "ARB_TYPE_ROUND_ROBIN": 1,
                        "ARB_LSB_HIGH_PRIORITY": 1,
                        "MAX_PKT": max_pkt,
                        "GAP": gap,
                    },
                )
            )
        points.append(make_point("axis_adapter", {"S_DATA_WIDTH": 8, "M_DATA_WIDTH": 32, "S_KEEP_ENABLE": 0, "M_KEEP_ENABLE": 1}))
        points.append(make_point("axis_adapter", {"S_DATA_WIDTH": 32, "M_DATA_WIDTH": 8, "S_KEEP_ENABLE": 1, "M_KEEP_ENABLE": 0}))
        points.append(make_point("axis_adapter", {"S_DATA_WIDTH": 8, "M_DATA_WIDTH": 8, "S_KEEP_ENABLE": 0, "M_KEEP_ENABLE": 0}))
        for c0, cmax, dec in ((2, 2, 1), (4, 4, 1), (4, 8, 1), (4, 8, 2)):
            points.append(
                make_point(
                    "bsg_ready_to_credit_flow_converter",
                    {"credit_initial_p": c0, "credit_max_val_p": cmax, "decimation_p": dec},
                )
            )
        points.append(make_point("parser_top", {}))
        return points

    if preset == "full":
        for dw in (8, 64):
            for outreg in (1, 0):
                points.append(make_point("skidbuffer", {"DW": dw, "OPT_OUTREG": outreg, "OPT_LOWPOWER": 0}))
            for rt in (1, 2):
                points.append(make_point("axis_register", {"DATA_WIDTH": dw, "REG_TYPE": rt}))
            for d in (2, 4, 8, 16, 32, 64, 128, 256, 512, 1024):
                points.append(make_point("axis_srl_fifo", {"DATA_WIDTH": dw, "DEPTH": d}))
                points.append(make_point("axis_fifo", {"DATA_WIDTH": dw, "DEPTH": d, "RAM_PIPELINE": 1}))
            for rt in (2, 1):
                for length in (1, 2, 4, 8, 16, 32):
                    points.append(
                        make_point(
                            "axis_pipeline_register",
                            {"DATA_WIDTH": dw, "REG_TYPE": rt, "LENGTH": length},
                        )
                    )
            for s_cnt in (2, 4, 8):
                for max_pkt in (2, 4):
                    for gap in (0, 1):
                        points.append(
                            make_point(
                                "axis_arb_mux",
                                {
                                    "S_COUNT": s_cnt,
                                    "DATA_WIDTH": dw,
                                    "ARB_TYPE_ROUND_ROBIN": 1,
                                    "ARB_LSB_HIGH_PRIORITY": 1,
                                    "MAX_PKT": max_pkt,
                                    "GAP": gap,
                                },
                            )
                        )
        points.append(make_point("axis_adapter", {"S_DATA_WIDTH": 8, "M_DATA_WIDTH": 32, "S_KEEP_ENABLE": 0, "M_KEEP_ENABLE": 1}))
        points.append(make_point("axis_adapter", {"S_DATA_WIDTH": 32, "M_DATA_WIDTH": 8, "S_KEEP_ENABLE": 1, "M_KEEP_ENABLE": 0}))
        points.append(make_point("axis_adapter", {"S_DATA_WIDTH": 8, "M_DATA_WIDTH": 8, "S_KEEP_ENABLE": 0, "M_KEEP_ENABLE": 0}))
        points.append(make_point("axis_adapter", {"S_DATA_WIDTH": 8, "M_DATA_WIDTH": 64, "S_KEEP_ENABLE": 0, "M_KEEP_ENABLE": 1}))
        points.append(make_point("axis_adapter", {"S_DATA_WIDTH": 64, "M_DATA_WIDTH": 8, "S_KEEP_ENABLE": 1, "M_KEEP_ENABLE": 0}))
        points.append(make_point("axis_adapter", {"S_DATA_WIDTH": 64, "M_DATA_WIDTH": 64, "S_KEEP_ENABLE": 1, "M_KEEP_ENABLE": 1}))
        for dec in (1, 2):
            for c0, cmax in ((2, 2), (4, 4), (4, 8), (16, 16), (64, 64)):
                points.append(
                    make_point(
                        "bsg_ready_to_credit_flow_converter",
                        {"credit_initial_p": c0, "credit_max_val_p": cmax, "decimation_p": dec},
                    )
                )
        points.append(make_point("parser_top", {}))
        return points

    raise ValueError(f"Unknown preset: {preset}")


def rtl_files_for_block(block: str, rtl_root: Path) -> tuple[list[Path], Path, str]:
    """Return (rtl_sources, wrapper_path, top_module)."""
    if block == "skidbuffer":
        return (
            [rtl_root / "wb2axip" / "rtl" / "skidbuffer.v"],
            WRAPPERS_DIR / "skidbuffer_prop.sv",
            "skidbuffer_prop",
        )
    if block == "axis_register":
        return (
            [rtl_root / "verilog-axis" / "rtl" / "axis_register.v"],
            WRAPPERS_DIR / "axis_register_prop.sv",
            "axis_register_prop",
        )
    if block == "axis_pipeline_register":
        return (
            [
                rtl_root / "verilog-axis" / "rtl" / "axis_register.v",
                rtl_root / "verilog-axis" / "rtl" / "axis_pipeline_register.v",
            ],
            WRAPPERS_DIR / "axis_pipeline_register_prop.sv",
            "axis_pipeline_register_prop",
        )
    if block == "axis_srl_fifo":
        return (
            [rtl_root / "verilog-axis" / "rtl" / "axis_srl_fifo.v"],
            WRAPPERS_DIR / "axis_srl_fifo_prop.sv",
            "axis_srl_fifo_prop",
        )
    if block == "axis_fifo":
        return (
            [rtl_root / "verilog-axis" / "rtl" / "axis_fifo.v"],
            WRAPPERS_DIR / "axis_fifo_prop.sv",
            "axis_fifo_prop",
        )
    if block == "axis_arb_mux":
        return (
            [
                rtl_root / "verilog-axis" / "rtl" / "priority_encoder.v",
                rtl_root / "verilog-axis" / "rtl" / "arbiter.v",
                rtl_root / "verilog-axis" / "rtl" / "axis_arb_mux.v",
            ],
            WRAPPERS_DIR / "axis_arb_mux_prop.sv",
            "axis_arb_mux_prop",
        )
    if block == "axis_adapter":
        return (
            [rtl_root / "verilog-axis" / "rtl" / "axis_adapter.v"],
            WRAPPERS_DIR / "axis_adapter_prop.sv",
            "axis_adapter_prop",
        )
    if block == "bsg_ready_to_credit_flow_converter":
        return (
            [
                rtl_root / "basejump_stl" / "bsg_misc" / "bsg_defines.sv",
                rtl_root / "basejump_stl" / "bsg_misc" / "bsg_counter_up_down_variable.sv",
                rtl_root / "basejump_stl" / "bsg_dataflow" / "bsg_ready_to_credit_flow_converter.sv",
            ],
            WRAPPERS_DIR / "bsg_ready_to_credit_flow_converter_prop.sv",
            "bsg_ready_to_credit_flow_converter_prop",
        )
    if block == "parser_top":
        return (
            [
                rtl_root / "itch-fpga" / "rtl" / "itch_pkg.sv",
                rtl_root / "itch-fpga" / "rtl" / "moldudp64_rx.sv",
                rtl_root / "itch-fpga" / "rtl" / "itch_parser.sv",
                rtl_root / "itch-fpga" / "rtl" / "parser_top.sv",
            ],
            WRAPPERS_DIR / "parser_top_prop.sv",
            "parser_top_prop",
        )
    raise ValueError(f"Unknown block: {block}")


def run_cmd_capture(cmd: list[str], line_idx: int = 0) -> str:
    try:
        res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=10)
        lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
        if not lines:
            return "unknown"
        return lines[line_idx] if abs(line_idx) < len(lines) else lines[-1]
    except Exception:
        return "unknown"


def collect_tool_versions() -> dict[str, str]:
    return {
        "sby": run_cmd_capture(["sby", "--version"]),
        "yosys": run_cmd_capture(["yosys", "-V"]),
        "rIC3": run_cmd_capture(["rIC3", "--version"]),
        "bitwuzla": run_cmd_capture(["bitwuzla", "--version"]),
        "boolector": run_cmd_capture(["boolector", "--version"]),
        "z3": run_cmd_capture(["z3", "--version"]),
        "yosys_abc": run_cmd_capture(["yosys-abc", "-c", "version"], line_idx=-1),
    }


def collect_machine_info() -> dict[str, Any]:
    cpu_model = "unknown"
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    except Exception:
        pass
    mem_total_kb = None
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemTotal:"):
                mem_total_kb = int(line.split()[1])
                break
    except Exception:
        pass
    return {
        "os": platform.system(),
        "kernel": platform.release(),
        "arch": platform.machine(),
        "hostname": platform.node(),
        "cpu_model": cpu_model,
        "cpu_count": os.cpu_count(),
        "mem_total_kb": mem_total_kb,
    }


def collect_pinned_commits(rtl_root: Path) -> dict[str, str]:
    commits: dict[str, str] = {}
    for name, path in (
        ("wb2axip", rtl_root / "wb2axip"),
        ("verilog-axis", rtl_root / "verilog-axis"),
        ("basejump_stl", rtl_root / "basejump_stl"),
        ("itch-fpga", rtl_root / "itch-fpga"),
        ("lean-stream", REPO_ROOT),
    ):
        if (path / ".git").exists():
            commits[name] = run_cmd_capture(["git", "-C", str(path), "rev-parse", "HEAD"])
        else:
            commits[name] = "unknown"
    return commits


def generate_sby_text(
    point: PointSpec,
    prop: str,
    engine: str,
    smt_solver: str,
    sby_depth: int,
    rtl_root: Path,
) -> str:
    rtl_sources, wrapper_path, top_mod = rtl_files_for_block(point.block, rtl_root)
    prop_macro = PROP_MACROS[prop]

    if engine == "smtbmc":
        engine_line = f"smtbmc {smt_solver}"
    elif engine == "abc_pdr":
        engine_line = "abc pdr"
    elif engine == "ric3":
        engine_line = "aiger rIC3"
    else:
        raise ValueError(f"Unknown engine: {engine}")

    chparams = [f"-set {k} {v}" for k, v in point.params.items()]
    if point.cap is not None and point.block != "parser_top":
        chparams.append(f"-set CAP {point.cap}")
    if point.lat is not None:
        chparams.append(f"-set LAT {point.lat}")
    if point.acc is not None:
        chparams.append(f"-set ACC {point.acc}")
    if point.wait_bound is not None:
        chparams.append(f"-set WAIT_BOUND {point.wait_bound}")

    script_lines = []
    if point.block == "parser_top":
        script_lines.append("plugin -i slang")
        all_files = " ".join(str(s) for s in [*rtl_sources, wrapper_path])
        script_lines.append(f"read_slang --formal -D{prop_macro} --top {top_mod} {all_files}")
        script_lines.append(f"prep -top {top_mod}")
    else:
        rtl_opts = []
        wrap_opts = []
        if point.block == "bsg_ready_to_credit_flow_converter":
            inc_dir = rtl_root / "basejump_stl" / "bsg_misc"
            rtl_opts = [f"-I{inc_dir}", "-DBSG_HIDE_FROM_SYNTHESIS"]
            wrap_opts = [f"-I{inc_dir}", "-DBSG_HIDE_FROM_SYNTHESIS"]
        opt_str = (" " + " ".join(rtl_opts)) if rtl_opts else ""
        wopt_str = (" " + " ".join(wrap_opts)) if wrap_opts else ""
        # Important: read upstream RTL WITHOUT -formal so built-in `ifdef FORMAL`
        # blocks (such as wb2axip/rtl/skidbuffer.v's) are not compiled alongside ours.
        for src in rtl_sources:
            script_lines.append(f"read_verilog -sv{opt_str} {src}")
        script_lines.append(f"read_verilog -sv -formal{wopt_str} -D{prop_macro} {wrapper_path}")
        if chparams:
            script_lines.append("chparam " + " ".join(chparams) + f" {top_mod}")
        script_lines.append(f"prep -top {top_mod}")

    return (
        "[options]\n"
        "mode prove\n"
        f"depth {sby_depth}\n"
        "\n"
        "[engines]\n"
        f"{engine_line}\n"
        "\n"
        "[script]\n"
        + "\n".join(script_lines)
        + "\n"
    )


def parse_engine_details(engine: str, workdir: Path, stdout_text: str) -> tuple[str, bool | None, int | None, str | None]:
    """Return (status, strengthening_invariants_needed, depth_reached, sby_status_raw)."""
    raw_match = re.findall(r"SBY .* DONE \((\w+), rc=(\d+)\)", stdout_text)
    sby_status_raw = f"{raw_match[-1][0]} (rc={raw_match[-1][1]})" if raw_match else None

    if "Status: PREUNSAT" in stdout_text or "Assumptions are unsatisfiable" in stdout_text:
        return ("PREUNSAT", None, None, sby_status_raw)

    depth_reached: int | None = None
    if engine == "smtbmc":
        base_steps = [int(m) for m in re.findall(r"Checking assertions in step (\d+)\.\.", stdout_text)]
        ind_steps = [int(m) for m in re.findall(r"Trying induction in step (\d+)\.\.", stdout_text)]
        if base_steps:
            depth_reached = max(base_steps)
        elif ind_steps:
            depth_reached = max(ind_steps)

        if raw_match and raw_match[-1][0] == "PASS":
            return ("PASS", False, depth_reached, sby_status_raw)
        if "returned FAIL for basecase" in stdout_text:
            return ("FAIL", False, depth_reached, sby_status_raw)
        if "returned FAIL for induction" in stdout_text:
            return ("INDUCTION_FAILED", True, depth_reached, sby_status_raw)
        return ("ERROR", None, depth_reached, sby_status_raw)

    if engine == "abc_pdr":
        abc_log = workdir / "engine_0" / "logfile.txt"
        log_text = abc_log.read_text(errors="replace") if abc_log.exists() else stdout_text
        frames = [int(m) for m in re.findall(r"^\s*(\d+)\s*:\s*0\b", log_text, flags=re.MULTILINE)]
        proved_frames = [int(m) for m in re.findall(r"in frame (\d+)", log_text)]
        all_frames = frames + proved_frames
        if all_frames:
            depth_reached = max(all_frames)
        if raw_match and raw_match[-1][0] == "PASS":
            return ("PASS", False, depth_reached, sby_status_raw)
        if raw_match and raw_match[-1][0] == "FAIL":
            return ("FAIL", False, depth_reached, sby_status_raw)
        return ("ERROR", None, depth_reached, sby_status_raw)

    if engine == "ric3":
        cex_steps = [int(m) for m in re.findall(r"Converted (\d+) time steps\.", stdout_text)]
        if cex_steps:
            depth_reached = max(cex_steps)
        if raw_match and raw_match[-1][0] == "PASS":
            return ("PASS", False, depth_reached, sby_status_raw)
        if raw_match and raw_match[-1][0] == "FAIL":
            return ("FAIL", False, depth_reached, sby_status_raw)
        return ("ERROR", None, depth_reached, sby_status_raw)

    return ("ERROR", None, None, sby_status_raw)


def parse_max_rss_kb(time_log: Path) -> int | None:
    if not time_log.exists():
        return None
    text = time_log.read_text(errors="replace")
    m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", text)
    return int(m.group(1)) if m else None


def run_one_job(
    point: PointSpec,
    prop: str,
    engine: str,
    *,
    rtl_root: Path,
    results_dir: Path,
    runs_dir: Path,
    smt_solver: str,
    timeout_sec: int,
    sby_depth: int | None,
    tool_versions: dict[str, str],
    machine: dict[str, Any],
    pinned_commits: dict[str, str],
    keep_runs: bool,
    force: bool,
) -> dict[str, Any]:
    job_id = f"{point.block}__{point.param_tag()}__{prop}__{engine}"
    result_path = results_dir / f"{job_id}.json"
    if result_path.exists() and not force:
        return json.loads(result_path.read_text())

    max_bound = max((b for b in (point.lat, point.wait_bound) if b is not None), default=0)
    effective_depth = sby_depth if sby_depth is not None else max(20, max_bound + 10)
    job_dir = runs_dir / job_id
    if job_dir.exists():
        shutil.rmtree(job_dir, ignore_errors=True)
    job_dir.mkdir(parents=True, exist_ok=True)

    sby_file = job_dir / f"{job_id}.sby"
    workdir = job_dir / "work"
    time_log = job_dir / "time.log"
    sby_file.write_text(generate_sby_text(point, prop, engine, smt_solver, effective_depth, rtl_root))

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
    memory_kb = parse_max_rss_kb(time_log)

    if timed_out:
        status, inv_needed, depth_reached, sby_status_raw = parse_engine_details(engine, workdir, stdout_text)
        status = "TIMEOUT"
        inv_needed = None
    else:
        status, inv_needed, depth_reached, sby_status_raw = parse_engine_details(engine, workdir, stdout_text)

    log_tail = "\n".join(stdout_text.strip().splitlines()[-15:]) if stdout_text.strip() else ""

    record: dict[str, Any] = {
        "job_id": job_id,
        "config": {
            "block": point.block,
            "params": point.params,
            "contract_bounds": {
                **({"cap": point.cap} if point.cap is not None else {}),
                **({"lat": point.lat} if point.lat is not None else {}),
                **({"acc": point.acc} if point.acc is not None else {}),
                **({"wait_bound": point.wait_bound} if point.wait_bound is not None else {}),
            },
            "property": prop,
            "engine": engine,
            "smt_solver": smt_solver if engine == "smtbmc" else None,
            "sby_depth": effective_depth,
            "timeout_sec": timeout_sec,
        },
        "status": status,
        "time_sec": elapsed_sec,
        "memory_kb": memory_kb,
        "depth_reached": depth_reached,
        "strengthening_invariants_needed": inv_needed,
        "strengthening_invariants_used": False,
        "sby_status_raw": sby_status_raw,
        "sby_returncode": returncode,
        "tool_versions": tool_versions,
        "machine": machine,
        "pinned_commits": pinned_commits,
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "log_tail": log_tail,
    }

    results_dir.mkdir(parents=True, exist_ok=True)
    tmp_path = results_dir / f".{job_id}.json.tmp"
    tmp_path.write_text(json.dumps(record, indent=2) + "\n")
    tmp_path.replace(result_path)

    if not keep_runs:
        shutil.rmtree(job_dir, ignore_errors=True)

    return record


def print_summary(results_dir: Path) -> None:
    files = sorted(results_dir.glob("*.json"))
    if not files:
        print(f"No result files found in {results_dir}")
        return
    all_records = [json.loads(f.read_text()) for f in files]
    superseded_count = sum(1 for r in all_records if r.get("superseded"))
    records = [r for r in all_records if not r.get("superseded")]
    counts: dict[str, int] = {}
    by_engine: dict[str, dict[str, int]] = {}
    print(f"{'Job ID':68s} {'Status':16s} {'Time(s)':>8s} {'RSS(KB)':>9s} {'Depth':>6s} {'Inv':>5s}")
    print("-" * 118)
    for r in records:
        st = r["status"]
        eng = r["config"]["engine"]
        counts[st] = counts.get(st, 0) + 1
        by_engine.setdefault(eng, {})
        by_engine[eng][st] = by_engine[eng].get(st, 0) + 1
        mem = str(r["memory_kb"]) if r["memory_kb"] is not None else "-"
        dep = str(r["depth_reached"]) if r["depth_reached"] is not None else "-"
        inv = "-" if r["strengthening_invariants_needed"] is None else ("yes" if r["strengthening_invariants_needed"] else "no")
        print(f"{r['job_id']:68s} {st:16s} {r['time_sec']:8.3f} {mem:>9s} {dep:>6s} {inv:>5s}")
    print("-" * 118)
    sup_note = f" (skipped {superseded_count} superseded)" if superseded_count else ""
    print(f"Total jobs: {len(records)}{sup_note} | Overall: {counts}")
    for eng in sorted(by_engine):
        print(f"  {eng:10s}: {by_engine[eng]}")


def main() -> None:
    maybe_reexec_in_wsl()

    parser = argparse.ArgumentParser(description="lean-stream SymbiYosys/rIC3 baseline sweep runner")
    parser.add_argument("--preset", choices=("smoke", "full"), default="smoke")
    parser.add_argument("--blocks", nargs="+", default=None, help="Filter blocks")
    parser.add_argument("--properties", nargs="+", choices=PROPERTIES, default=list(PROPERTIES))
    parser.add_argument("--engines", nargs="+", choices=ENGINES, default=list(ENGINES))
    parser.add_argument("--smt-solver", default="bitwuzla", choices=("bitwuzla", "boolector", "z3"))
    parser.add_argument("--timeout", type=int, default=60, help="Per-job timeout in seconds")
    parser.add_argument("--sby-depth", type=int, default=None, help="Override SBY depth")
    parser.add_argument("--rtl-root", type=Path, default=Path("/mnt/c/dev/scratch/rtl"))
    parser.add_argument("--results-dir", type=Path, default=DEFAULT_RESULTS_DIR)
    parser.add_argument("--runs-dir", type=Path, default=DEFAULT_RUNS_DIR)
    parser.add_argument("--keep-runs", action="store_true")
    parser.add_argument("--force", action="store_true", help="Re-run even if result JSON exists")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--summary", action="store_true", help="Print summary of existing results and exit")
    args = parser.parse_args()

    if args.summary:
        print_summary(args.results_dir)
        return

    points = build_preset_points(args.preset)
    if args.blocks:
        allowed = set(args.blocks)
        points = [p for p in points if p.block in allowed]

    jobs: list[tuple[PointSpec, str, str]] = []
    selected_props = set(args.properties)
    for p in points:
        for prop in properties_for_block(p.block):
            if prop not in selected_props:
                continue
            for eng in args.engines:
                jobs.append((p, prop, eng))

    if args.dry_run:
        for p, prop, eng in jobs:
            job_id = f"{p.block}__{p.param_tag()}__{prop}__{eng}"
            exists = (args.results_dir / f"{job_id}.json").exists()
            bounds_str = ", ".join(
                f"{k}={v}"
                for k, v in (
                    ("CAP", p.cap),
                    ("LAT", p.lat),
                    ("ACC", p.acc),
                    ("WAIT", p.wait_bound),
                )
                if v is not None
            )
            print(f"{'[SKIP]' if (exists and not args.force) else '[RUN ]'} {job_id} ({bounds_str or 'no-bounds'})")
        print(f"Total configured jobs: {len(jobs)}")
        return

    tool_versions = collect_tool_versions()
    machine = collect_machine_info()
    pinned_commits = collect_pinned_commits(args.rtl_root)

    print(f"Running {len(jobs)} jobs (preset={args.preset}, timeout={args.timeout}s, solver={args.smt_solver})")
    print(f"Tool versions: {tool_versions}")
    print(f"Pinned commits: {pinned_commits}")

    for idx, (p, prop, eng) in enumerate(jobs, 1):
        job_id = f"{p.block}__{p.param_tag()}__{prop}__{eng}"
        result_path = args.results_dir / f"{job_id}.json"
        if result_path.exists() and not args.force:
            print(f"[{idx}/{len(jobs)}] SKIP (exists) {job_id}", flush=True)
            continue
        res = run_one_job(
            p,
            prop,
            eng,
            rtl_root=args.rtl_root,
            results_dir=args.results_dir,
            runs_dir=args.runs_dir,
            smt_solver=args.smt_solver,
            timeout_sec=args.timeout,
            sby_depth=args.sby_depth,
            tool_versions=tool_versions,
            machine=machine,
            pinned_commits=pinned_commits,
            keep_runs=args.keep_runs,
            force=args.force,
        )
        print(
            f"[{idx}/{len(jobs)}] {job_id} -> {res['status']} "
            f"({res['time_sec']:.2f}s, rss={res['memory_kb']}KB, depth={res['depth_reached']})",
            flush=True,
        )

    print("\n=== SWEEP SUMMARY ===")
    print_summary(args.results_dir)


if __name__ == "__main__":
    main()
