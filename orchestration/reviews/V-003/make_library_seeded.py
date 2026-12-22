"""V-003 fix (worker): produce the library versions of Proofs/Blocks/{AxisRegister,SkidBuffer}.lean
with every block theorem stated for the seeded post-reset stage (`*_seeded`, seeds explicit), and
the original names kept as one-line corollaries for the canonical stage. Output: V-003/lib/."""
import re, pathlib
root = pathlib.Path(__file__).resolve().parents[3]
out = pathlib.Path(__file__).resolve().parent / "lib"

AX_NOTE = """
/-! Every block contract below is proved for the seeded post-reset stage (`afterReset`,
`simpleAfterReset`): ready/valid cleared by reset, payload registers holding arbitrary values
(PROOF_PLAN ground rule, V-002 V2-1). The canonical-name theorems at the end are the zero-seed
corollaries, kept for existing users. -/
"""
SK_NOTE = """
/-! Every block contract below is proved for the seeded post-reset stage (`combAfterReset`,
`regAfterReset`): valid bits cleared by reset, payload registers holding arbitrary values unless
low-power mode clears them (PROOF_PLAN ground rule, V-002 V2-1). The canonical-name theorems at the
end are the zero-seed corollaries, kept for existing users. -/
"""

def axis(src):
    canon = []
    src = src.replace("open SmallBuffer\n", "open SmallBuffer\n" + AX_NOTE, 1)
    src = src.replace("variable {w : Nat}", "variable {w : Nat} {d0 t0 : BitVec (w + 1)}", 1)
    src = src.replace("(stage w)", "(afterReset w d0 t0)").replace("(simple w)", "(simpleAfterReset w d0)")
    src = src.replace("simp [Stage.state, stage, skidInv]", "simp [Stage.state, afterReset, stage, skidInv]")
    src = src.replace("simp [Stage.state, simple, simpleInv]", "simp [Stage.state, simpleAfterReset, simple, simpleInv]")
    src = src.replace("skidInv_state e t", "skidInv_state (d0 := d0) (t0 := t0) e t")
    src = src.replace("simpleInv_state e t", "simpleInv_state (d0 := d0) e t")
    lines = []
    for ln in src.splitlines():
        m = re.match(r"theorem (\w+) \((w|w B) : Nat\) : (.*)$", ln)
        if m and "AfterReset" in ln or m and "afterReset" in ln:
            name, ws, rest = m.groups()
            skid = "afterReset w d0 t0" in rest
            seeds = "(d0 t0 : BitVec (w + 1))" if skid else "(d0 : BitVec (w + 1))"
            sargs = "0 0" if skid else "0"
            ln = f"theorem {name}_seeded ({ws} : Nat) {seeds} : {rest}"
            crest = rest.replace("(afterReset w d0 t0)", "(stage w)").replace("(simpleAfterReset w d0)", "(simple w)")
            crest = crest.removesuffix(" := by").removesuffix(" where").removesuffix(" :=")
            canon.append((name, ws, crest, sargs))
        lines.append(ln)
    src = "\n".join(lines) + "\n"
    for name, call in [("stage_outStable", "w d0 t0"), ("stage_stall", "w d0 t0"), ("stage_nonVacuous", "w d0 t0"),
                       ("simple_accept", "w d0"), ("simple_latency", "w d0")]:
        src = re.sub(rf"\b{name} w\b", f"{name}_seeded {call}", src)
    corol = ["", "/-! Canonical (zero-seed) stages: one-line corollaries of the seeded theorems. -/", ""]
    for name, ws, crest, sargs in canon:
        args = "w B" if ws == "w B" else "w"
        corol.append(f"theorem {name} ({ws} : Nat) : {crest} := {name}_seeded {args} {sargs}")
    corol.append("")
    return src.replace("\nend StreamLib.AxisRegister", "\n".join(corol) + "\nend StreamLib.AxisRegister")

def skid(src):
    canon = []
    src = src.replace("open SmallBuffer\n", "open SmallBuffer\n" + SK_NOTE, 1)
    src = src.replace("variable {w : Nat} {lp : Bool}", "variable {w : Nat} {lp : Bool} {h0 o0 : BitVec w}", 1)
    src = src.replace("(comb w lp)", "(combAfterReset w lp h0)").replace("(reg w lp)", "(regAfterReset w lp h0 o0)")
    src = src.replace("simp [regInv, Stage.state, reg]", "simp [regInv, Stage.state, regAfterReset, reg]")
    lines = []
    for ln in src.splitlines():
        m = re.match(r"theorem (\w+) \(w : Nat\) \(lp : Bool\) : (.*)$", ln)
        if m and "AfterReset" in ln:
            name, rest = m.groups()
            reg = "regAfterReset" in rest
            seeds = "(h0 o0 : BitVec w)" if reg else "(h0 : BitVec w)"
            ln = f"theorem {name}_seeded (w : Nat) (lp : Bool) {seeds} : {rest}"
            crest = rest.replace("(combAfterReset w lp h0)", "(comb w lp)").replace("(regAfterReset w lp h0 o0)", "(reg w lp)")
            crest = crest.removesuffix(" := by").removesuffix(" where").removesuffix(" :=")
            canon.append((name, crest, "0 0" if reg else "0"))
        lines.append(ln)
    src = "\n".join(lines) + "\n"
    for name, call in [("comb_outStable", "w lp h0"), ("comb_stall", "w lp h0"), ("comb_nonVacuous", "w lp h0"),
                       ("reg_outStable", "w lp h0 o0"), ("reg_stall", "w lp h0 o0"), ("reg_nonVacuous", "w lp h0 o0")]:
        src = re.sub(rf"\b{name} w lp\b", f"{name}_seeded {call}", src)
    corol = ["", "/-! Canonical (zero-seed) stages: one-line corollaries of the seeded theorems. -/", "",
             "private theorem comb_eq_seeded (w : Nat) (lp : Bool) : comb w lp = combAfterReset w lp 0 := by",
             "  cases lp <;> rfl",
             "private theorem reg_eq_seeded (w : Nat) (lp : Bool) : reg w lp = regAfterReset w lp 0 0 := by",
             "  cases lp <;> rfl", ""]
    for name, crest, sargs in canon:
        eq = "reg_eq_seeded" if name.startswith("reg") else "comb_eq_seeded"
        corol.append(f"theorem {name} (w : Nat) (lp : Bool) : {crest} := by rw [{eq}]; exact {name}_seeded w lp {sargs}")
    corol.append("")
    return src.replace("\nend StreamLib.SkidBuffer", "\n".join(corol) + "\nend StreamLib.SkidBuffer")

out.mkdir(exist_ok=True)
a = (root / "StreamLib/Proofs/Blocks/AxisRegister.lean").read_text(encoding="utf-8")
s = (root / "StreamLib/Proofs/Blocks/SkidBuffer.lean").read_text(encoding="utf-8")
assert "_seeded" not in a and "_seeded" not in s, "library files already converted"
(out / "AxisRegister.lean").write_text(axis(a), encoding="utf-8")
(out / "SkidBuffer.lean").write_text(skid(s), encoding="utf-8")
print("wrote", out)
