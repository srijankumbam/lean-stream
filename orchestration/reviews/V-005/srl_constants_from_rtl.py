"""V-005: AxisSrlFifo constants needed by Verilator RTL traces (T-010, axi-legal), vs T-024's proved bundle
(L = max 1 (depth-1), L0 = 1, C = depth)."""
import json
from pathlib import Path
V1 = Path(__file__).resolve().parents[3] / "translator/v1"
for inst, depth in (("Srl2", 2), ("Srl4", 4), ("Srl16", 16)):
    mod = next(iter(json.load(open(V1 / inst / "netlist.json"))["modules"].values()))
    ins = [k for k, v in mod["ports"].items() if v["direction"] == "input" and k != "clk"]
    outs = [k for k, v in mod["ports"].items() if v["direction"] == "output"]
    S = [list(map(int, l.split())) for l in (V1 / inst / "axi-legal.stimulus.txt").read_text().splitlines()]
    R = [list(map(int, l.split())) for l in (V1 / inst / "axi-legal.rtl.txt").read_text().splitlines()]
    rst, iv, orr = ins.index("rst"), ins.index("s_axis_tvalid"), ins.index("m_axis_tready")
    ir, ov = outs.index("s_axis_tready"), outs.index("m_axis_tvalid")
    fin = [t for t, (s, r) in enumerate(zip(S, R)) if not s[rst] and s[iv] and r[ir]]
    fout = [t for t, (s, r) in enumerate(zip(S, R)) if not s[rst] and r[ov] and s[orr]]
    pre = [0]
    for s, r in zip(S, R):
        pre.append(pre[-1] + (1 if (not s[rst] and r[ov] and not s[orr]) else 0))
    L = L0 = occmax = 0; oi = 0
    for k in range(len(fout)):
        while oi < len(fout) and fout[oi] < fin[k]: oi += 1
        occ = k - oi; occmax = max(occmax, occ)
        st = pre[fout[k]] - pre[fin[k]]
        L = max(L, fout[k] - fin[k] - st); L0 = max(L0, fout[k] - fin[k] - occ - st)
    print(f"{inst}: items={len(fout)} needed L={L} (proved {max(1, depth - 1)}), L0={L0} (proved 1), max occupancy={occmax} (C={depth})")
