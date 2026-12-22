"""V-003: one RTL mutant per new T-017 wrapper, plus an unmutated control.

Run inside WSL:  python3 run_mutants.py <work_dir>
Copies the needed third-party RTL into <work_dir>/rtl, applies one textual
mutation per block (each target must occur exactly once), generates SBY files
with baseline/sweep.py's own generator (imported, not modified), and runs them.
Writes nothing under baseline/ or eval/.
"""
import shutil, subprocess, sys, json, os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

REPO = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(REPO / "baseline"))
import sweep  # noqa: E402

SRC_RTL = Path("/mnt/c/dev/scratch/rtl")
WORK = Path(sys.argv[1]).resolve()

# (name, block, params, property, engine, file, old, new); old=None means control
JOBS = [
    ("arb_ctrl", "axis_arb_mux", dict(S_COUNT=2, DATA_WIDTH=8, ARB_TYPE_ROUND_ROBIN=1, ARB_LSB_HIGH_PRIORITY=1, MAX_PKT=2, GAP=0),
     "bounded_wait", "abc_pdr", None, None, None),
    ("arb_mut_fixed_priority", "axis_arb_mux", dict(S_COUNT=2, DATA_WIDTH=8, ARB_TYPE_ROUND_ROBIN=0, ARB_LSB_HIGH_PRIORITY=1, MAX_PKT=2, GAP=0),
     "bounded_wait", "abc_pdr", None, None, None),
    ("arb_mut_release_midpacket", "axis_arb_mux", dict(S_COUNT=2, DATA_WIDTH=8, ARB_TYPE_ROUND_ROBIN=1, ARB_LSB_HIGH_PRIORITY=1, MAX_PKT=2, GAP=0),
     "safety", "smtbmc", "verilog-axis/rtl/axis_arb_mux.v",
     "(LAST_ENABLE ? s_axis_tlast_reg : {S_COUNT{1'b1}})", "({S_COUNT{1'b1}})"),
    ("adapter_ctrl", "axis_adapter", dict(S_DATA_WIDTH=8, M_DATA_WIDTH=32, S_KEEP_ENABLE=0, M_KEEP_ENABLE=1),
     "safety", "abc_pdr", None, None, None),
    ("adapter_mut_wrong_slot", "axis_adapter", dict(S_DATA_WIDTH=8, M_DATA_WIDTH=32, S_KEEP_ENABLE=0, M_KEEP_ENABLE=1),
     "safety", "abc_pdr", "verilog-axis/rtl/axis_adapter.v",
     "                m_axis_tdata_reg[seg_reg*SEG_DATA_WIDTH +: SEG_DATA_WIDTH] <= s_axis_tdata;\n",
     "                m_axis_tdata_reg[0*SEG_DATA_WIDTH +: SEG_DATA_WIDTH] <= s_axis_tdata;\n"),
    ("credit_ctrl", "bsg_ready_to_credit_flow_converter", dict(credit_initial_p=2, credit_max_val_p=2, decimation_p=1),
     "credit_safe", "abc_pdr", None, None, None),
    ("credit_mut_ignore_credit", "bsg_ready_to_credit_flow_converter", dict(credit_initial_p=2, credit_max_val_p=2, decimation_p=1),
     "credit_safe", "abc_pdr", "basejump_stl/bsg_dataflow/bsg_ready_to_credit_flow_converter.sv",
     "assign ready_and_o = (credit_cnt!=0);", "assign ready_and_o = 1'b1;"),
    ("parser_ctrl", "parser_top", {}, "safety", "smtbmc", None, None, None),
    ("parser_mut_valid_at_reset", "parser_top", {}, "safety", "smtbmc", "itch-fpga/rtl/itch_parser.sv",
     "            cmd_valid       <= 1'b0;", "            cmd_valid       <= 1'b1;"),
]

TREES = ["verilog-axis/rtl", "basejump_stl/bsg_misc", "basejump_stl/bsg_dataflow", "itch-fpga/rtl"]

def prepare(name, rel, old, new):
    root = WORK / name / "rtl"
    if root.exists():
        shutil.rmtree(root)
    for t in TREES:
        shutil.copytree(SRC_RTL / t, root / t)
    if old is not None:
        p = root / rel
        text = p.read_text()
        assert text.count(old) == 1, (name, text.count(old))
        p.write_text(text.replace(old, new))
    return root

def run(job):
    name, block, params, prop, engine, rel, old, new = job
    rtl_root = prepare(name, rel, old, new)
    point = sweep.make_point(block, params)
    sby = sweep.generate_sby_text(point, prop, engine, "bitwuzla", 20, rtl_root)
    d = WORK / name
    (d / "job.sby").write_text(sby)
    if (d / "job").exists():
        shutil.rmtree(d / "job")
    env = dict(os.environ, PATH=os.path.expanduser("~/tools/oss-cad-suite/bin") + ":" + os.environ["PATH"])
    p = subprocess.run(["timeout", "300", "sby", "-f", "job.sby"], cwd=d, env=env,
                       capture_output=True, text=True)
    status = (d / "job" / "status").read_text().strip() if (d / "job" / "status").exists() else "NO_STATUS"
    tail = [l for l in p.stdout.splitlines() if "summary" in l or "DONE" in l or "Assert failed" in l][-6:]
    return dict(name=name, block=block, prop=prop, engine=engine, mutated=old is not None,
                rc=p.returncode, status=status, tail=tail)

if len(sys.argv) > 2:
    keep = set(sys.argv[2].split(","))
    JOBS = [j for j in JOBS if j[0] in keep]

with ThreadPoolExecutor(max_workers=4) as ex:
    results = list(ex.map(run, JOBS))
for r in results:
    print(json.dumps(r))
