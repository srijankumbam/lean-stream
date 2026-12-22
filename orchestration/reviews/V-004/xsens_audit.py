"""V-004: recompute T-016's X-sensitivity claims from the raw trace files.

For each instance, mode and Verilator seed: compare the random-X RTL trace with the
zero-completion RTL trace and the Lean trace, cycle by cycle and port by port, with no
reliance on T-016's JSON summaries. Classify each differing port as handshake/status, or
as payload with its valid signal low (in both traces) or high (in either).
Reset handling is derived from the stimulus: the first cycle after the initial reset run.
"""
import json, sys
from pathlib import Path
from collections import Counter, defaultdict

ROOT = Path(__file__).resolve().parents[3]
V1, T16 = ROOT / "translator/v1", ROOT / "translator/t016"

def ports(inst):
    for d in (V1 / inst, T16 / inst):
        if (d / "netlist.json").exists():
            mod = next(iter(json.load(open(d / "netlist.json"))["modules"].values()))
            p = mod["ports"]
            outs = [k for k, v in p.items() if v["direction"] == "output"]
            ins = [k for k, v in p.items() if v["direction"] == "input" and k not in ("clk", "i_clk", "clk_i", "aclk")]
            return ins, outs
    raise FileNotFoundError(inst)

def valid_of(port, outs):
    if port.startswith("m_axis_t") and port != "m_axis_tvalid" and "m_axis_tvalid" in outs:
        return "m_axis_tvalid"
    if port == "o_data" and "o_valid" in outs:
        return "o_valid"
    if port.startswith("cmd_") and port != "cmd_valid":
        return "cmd_valid"
    return None  # handshake / status / valid itself: always relevant

def rows(path):
    return [list(map(int, l.split())) for l in path.read_text().splitlines()]

def reset_end(stim, ins):
    ri = next(i for i, n in enumerate(ins) if n in ("rst", "reset", "reset_i", "i_reset", "rst_i", "areset"))
    t = 0
    while stim[t][ri] == 1:
        t += 1
    return t, ri

tot = Counter(); per = []
insts = sorted(p.name for p in V1.iterdir() if p.is_dir()) + ["Credit2D2", "Credit4D2", "Credit8D2"]
for inst in insts:
    ins, outs = ports(inst)
    udir = T16 / inst / "obj_dir" / "unique"
    for f in sorted(udir.glob("*.unique-*.rtl.txt")):
        mode, seed = f.name.split(".unique-")[0], f.name.split(".unique-")[1].split(".")[0]
        base = (V1 / inst) if (V1 / inst / f"{mode}.rtl.txt").exists() else (T16 / inst)
        z, lean, stim0 = rows(base / f"{mode}.rtl.txt"), rows(base / f"{mode}.lean.txt"), rows(base / f"{mode}.stimulus.txt")
        u, stimu = rows(f), rows(udir / f"{mode}.unique-{seed}.stimulus.txt")
        assert stimu == stim0, (inst, mode, seed, "replayed stimulus differs")
        assert z == lean, (inst, mode, "zero RTL != Lean")
        assert len(u) == len(z) == 10000 and all(len(r) == len(outs) for r in u)
        rend, ri = reset_end(stim0, ins)
        c = Counter(); first_bad = None
        for t, (a, b) in enumerate(zip(z, u)):
            if a == b:
                continue
            c["diff_cycles"] += 1
            pre = t < rend
            c["pre_reset_cycles" if pre else "post_cycles"] += 1
            kinds = set()
            for i, (x, y) in enumerate(zip(a, b)):
                if x == y:
                    continue
                v = valid_of(outs[i], outs)
                if v is None:
                    kinds.add("control:" + outs[i])
                else:
                    vi = outs.index(v)
                    kinds.add("payload_valid_high:" + outs[i] if (a[vi] or b[vi]) else "payload_invalid")
            if not pre:
                if any(k.startswith(("control", "payload_valid_high")) for k in kinds):
                    c["post_relevant_cycles"] += 1
                    first_bad = first_bad or (t, sorted(kinds))
                if stim0[t][ri] == 1:
                    c["post_cycles_in_later_reset"] += 1
            else:
                for k in kinds:
                    c["pre:" + k.split(":")[0]] += 1
        per.append((inst, mode, seed, rend, dict(c), first_bad))
        tot.update({k: v for k, v in c.items() if not k.startswith("pre:")})
        tot["runs"] += 1
        if c["diff_cycles"]:
            tot["runs_with_diff"] += 1
        if c["post_cycles"]:
            tot["runs_with_post_diff"] += 1

agg = defaultdict(lambda: [0, set()])
for inst, mode, seed, rend, c, fb in per:
    key = (inst, mode, c.get("diff_cycles", 0), c.get("post_cycles", 0), c.get("post_relevant_cycles", 0), rend)
    agg[key][0] += 1; agg[key][1].add(seed)
print("instance mode diff post post_relevant reset_end  #seeds")
for k, (n, s) in sorted(agg.items()):
    if k[2]:
        print(*k, n)
print("instances:", len(insts), "zero-diff (instance,mode) groups:", sum(1 for k in agg if not k[2]))
print("TOTAL", dict(tot))
bad = [p for p in per if p[5]]
print("post-reset relevant differences:", bad[:5] if bad else "none")
