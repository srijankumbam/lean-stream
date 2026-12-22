"""V-005: the empty-FIFO latency of axis_fifo, measured on Verilator RTL traces (T-010, zero completion).

For every item k: tIn = cycle of input transfer k, tOut = cycle of output transfer k,
occ = items accepted before tIn and not yet delivered at tIn (the spec's occupancy),
st = output stall cycles in [tIn, tOut). The spec's LatencyOccupancyBound L0 needs
L0 >= tOut - tIn - occ - st for every k (take T = tOut - 1). Reports the max, and the
distribution for items entering an empty FIFO.
"""
from pathlib import Path
from collections import Counter
V1 = Path(__file__).resolve().parents[3] / "translator/v1"
# inputs: rst tdata tkeep tvalid tlast tid tdest tuser m_tready pause_req
# outputs: s_tready m_tdata m_tkeep m_tvalid ...
for inst in ("Fifo4", "Fifo16", "Fifo64"):
    S = [list(map(int, l.split())) for l in (V1 / inst / "axi-legal.stimulus.txt").read_text().splitlines()]
    R = [list(map(int, l.split())) for l in (V1 / inst / "axi-legal.rtl.txt").read_text().splitlines()]
    fin = [t for t, (s, r) in enumerate(zip(S, R)) if not s[0] and s[3] and r[0]]
    fout = [t for t, (s, r) in enumerate(zip(S, R)) if not s[0] and r[3] and s[8]]
    stall = [1 if (not s[0] and r[3] and not s[8]) else 0 for s, r in zip(S, R)]
    pre = [0]
    for x in stall:
        pre.append(pre[-1] + x)
    need, empty = [], Counter()
    oi = 0
    for k, tin in enumerate(fin[:len(fout)]):
        tout = fout[k]
        while oi < len(fout) and fout[oi] < tin:
            oi += 1
        occ = k - oi
        req = tout - tin - occ - (pre[tout] - pre[tin])
        need.append(req)
        if occ == 0:
            empty[(tout - tin, pre[tout] - pre[tin])] += 1
    print(f"{inst}: items={len(need)} required L0 = max {max(need)}; "
          f"empty-entry (latency, out-stalls) histogram: {dict(sorted(empty.items())[:6])}")

# Scalar LatencyBound L needs L >= tOut - tIn - st for every k (no occupancy term).
for inst, depth in (("Fifo4", 4), ("Fifo16", 16), ("Fifo64", 64)):
    S = [list(map(int, l.split())) for l in (V1 / inst / "axi-legal.stimulus.txt").read_text().splitlines()]
    R = [list(map(int, l.split())) for l in (V1 / inst / "axi-legal.rtl.txt").read_text().splitlines()]
    fin = [t for t, (s, r) in enumerate(zip(S, R)) if not s[0] and s[3] and r[0]]
    fout = [t for t, (s, r) in enumerate(zip(S, R)) if not s[0] and r[3] and s[8]]
    pre = [0]
    for s, r in zip(S, R):
        pre.append(pre[-1] + (1 if (not s[0] and r[3] and not s[8]) else 0))
    occmax = 0; oi = 0
    for k, tin in enumerate(fin[:len(fout)]):
        while oi < len(fout) and fout[oi] < tin: oi += 1
        occmax = max(occmax, k - oi)
    L = max(fout[k] - fin[k] - (pre[fout[k]] - pre[fin[k]]) for k in range(len(fout)))
    print(f"{inst}: scalar L needed on trace = {L}; sweep LAT = DEPTH+RAM_PIPELINE = {depth + 1}; max occupancy seen = {occmax}")
