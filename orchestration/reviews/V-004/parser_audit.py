"""V-004: independent check of T-016's protocol-aware parser stimulus.

1. Parse translator/t016/Parser/packets.protocol-aware.txt (byte, tlast per line) as
   MoldUDP64 packets: 10-byte session, 8-byte sequence, 2-byte count, then per message a
   2-byte big-endian length and the ITCH 5.0 body. Check TLAST placement, consecutive
   sequence numbers, and per-type ITCH 5.0 lengths.
2. Replay the handshake from the stimulus and the zero-completion RTL trace: count the bytes,
   packets and messages actually accepted, and the command transfers, with their op codes.
"""
from pathlib import Path
from collections import Counter
D = Path(__file__).resolve().parents[3] / "translator/t016/Parser"
ITCH_LEN = {"A": 36, "F": 40, "E": 31, "C": 36, "X": 23, "D": 19, "U": 35,
            "S": 12, "R": 39, "H": 25, "Y": 20, "L": 26, "V": 35, "W": 12, "K": 28, "J": 35,
            "h": 21, "P": 44, "Q": 40, "B": 19, "I": 50, "N": 20, "O": 48}
pk = [tuple(map(int, l.split())) for l in (D / "packets.protocol-aware.txt").read_text().splitlines()]
packets, cur = [], []
for b, last in pk:
    cur.append(b)
    if last:
        packets.append(bytes(cur)); cur = []
trailing = len(cur)
errs, types, seqs, sessions, nmsg = [], Counter(), [], set(), 0
msg_bounds = []  # cumulative byte offset at which each message ends
off = 0
for p in packets:
    sessions.add(p[:10]); seq = int.from_bytes(p[10:18], "big"); cnt = int.from_bytes(p[18:20], "big")
    seqs.append((seq, cnt)); i = 20
    for _ in range(cnt):
        ln = int.from_bytes(p[i:i + 2], "big"); body = p[i + 2:i + 2 + ln]; i += 2 + ln
        t = chr(body[0]) if body else "?"
        types[t] += 1; nmsg += 1; msg_bounds.append(off + i)
        if ITCH_LEN.get(t) != ln:
            errs.append(f"type {t} length {ln}")
    if i != len(p):
        errs.append(f"packet length {len(p)} != parsed {i}")
    off += len(p)
consec = all(s2 == s1 + c1 for (s1, c1), (s2, _) in zip(seqs, seqs[1:]))
print(f"packets={len(packets)} messages={nmsg} trailing_bytes_without_tlast={trailing} sessions={len(sessions)}")
print(f"first_seq={seqs[0][0]} consecutive_sequences={consec} counts={Counter(c for _, c in seqs)}")
print("types:", dict(types), "framing errors:", errs[:5] or "none")

# handshake replay (stimulus columns: rst s_tvalid s_tdata s_tlast cmd_ready; RTL column 0 s_tready, 1 cmd_valid, 2 cmd_op)
stim = [list(map(int, l.split())) for l in (D / "protocol-aware.stimulus.txt").read_text().splitlines()]
rtl = [list(map(int, l.split())) for l in (D / "protocol-aware.rtl.txt").read_text().splitlines()]
acc = [(s[2], s[3]) for s, r in zip(stim, rtl) if s[0] == 0 and s[1] and r[0]]
assert [a for a in acc] == [tuple(x) for x in pk[:len(acc)]], "accepted bytes are not a prefix of the packet stream"
pk_done = sum(1 for _, l in acc if l)
msgs_done = sum(1 for e in msg_bounds if e <= len(acc))
cmds = [r[2] for s, r in zip(stim, rtl) if s[0] == 0 and r[1] and s[4]]
print(f"accepted bytes={len(acc)} of {len(pk)}; complete packets={pk_done}; complete messages={msgs_done}")
print(f"command transfers={len(cmds)} op codes={dict(Counter(cmds))}")
busy = sum(1 for s, r in zip(stim, rtl) if s[0] == 0 and r[1] and not s[4])
idle_src = sum(1 for s in stim if s[0] == 0 and not s[1])
print(f"cycles cmd_valid&&!cmd_ready={busy}; cycles source idle={idle_src}; cycles s_tvalid&&!s_tready={sum(1 for s, r in zip(stim, rtl) if s[0]==0 and s[1] and not r[0])}")
