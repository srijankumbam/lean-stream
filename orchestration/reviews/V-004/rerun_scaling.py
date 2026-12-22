"""V-004: rerun T-022 scaling probes into a temp dir (never into scaling_t022/).

Usage (inside WSL): python3 rerun_scaling.py <results_dir> <runs_dir> <timeout> [substring ...]
Only jobs whose block/params/property tag contains every given substring are run.
"""
import sys
from pathlib import Path
REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO / "baseline"))
import run_scaling  # noqa: E402

res, runs, timeout, *subs = sys.argv[1:]
assert "scaling_t022" not in res and "scratchpad" in res, res
orig = run_scaling.scaling_jobs
def tag(j):
    return f"{j['block']}__{run_scaling.param_tag(j['params'])}__{j['property']}"
run_scaling.scaling_jobs = lambda: [j for j in orig() if all(s in tag(j) for s in subs)]
print("selected:", [tag(j) for j in run_scaling.scaling_jobs()], flush=True)
sys.argv = ["run_scaling.py", "--results-dir", res, "--runs-dir", runs, "--timeout", timeout]
run_scaling.main()
