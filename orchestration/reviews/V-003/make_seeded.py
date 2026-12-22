"""V-003 experiment: restate the T-020 block proofs for every post-reset seed.

Reads StreamLib/Proofs/Blocks/{AxisRegister,SkidBuffer}.lean and writes copies
in this folder whose stages are the seeded `afterReset` models, with the
payload seeds as universally quantified (implicit) arguments. The proof
scripts are otherwise unchanged. Not part of the library.
"""
import re, sys, pathlib

root = pathlib.Path(__file__).resolve().parents[3]
out = pathlib.Path(__file__).resolve().parent

def axis(src: str) -> str:
    src = src.replace("namespace StreamLib.AxisRegister", "namespace StreamLib.AxisRegister.V003Seeded")
    src = src.replace("end StreamLib.AxisRegister", "end StreamLib.AxisRegister.V003Seeded")
    src = src.replace("variable {w : Nat}", "variable {w : Nat} {d0 t0 : BitVec (w + 1)}", 1)
    src = src.replace("(stage w)", "(afterReset w d0 t0)")
    src = src.replace("(simple w)", "(simpleAfterReset w d0)")
    src = src.replace("simp [Stage.state, stage, skidInv]", "simp [Stage.state, afterReset, stage, skidInv]")
    src = src.replace("simp [Stage.state, simple, simpleInv]", "simp [Stage.state, simpleAfterReset, simple, simpleInv]")
    lines = []
    for ln in src.splitlines():
        if ln.startswith("theorem") and "AfterReset" in ln or ln.startswith("theorem") and "afterReset" in ln:
            ln = ln.replace("(w : Nat) ", "").replace("(w B : Nat)", "(B : Nat)")
        lines.append(ln)
    src = "\n".join(lines) + "\n"
    for name in ["stage_outStable", "stage_stall", "stage_nonVacuous", "simple_accept", "simple_latency"]:
        src = re.sub(rf"\b{name} w\b", name, src)
    src = src.replace("skidInv_state e t", "skidInv_state (d0 := d0) (t0 := t0) e t")
    src = src.replace("simpleInv_state e t", "simpleInv_state (d0 := d0) e t")
    return src

def skid(src: str) -> str:
    src = src.replace("namespace StreamLib.SkidBuffer", "namespace StreamLib.SkidBuffer.V003Seeded")
    src = src.replace("end StreamLib.SkidBuffer", "end StreamLib.SkidBuffer.V003Seeded")
    src = src.replace("variable {w : Nat} {lp : Bool}", "variable {w : Nat} {lp : Bool} {h0 o0 : BitVec w}", 1)
    src = src.replace("(comb w lp)", "(combAfterReset w lp h0)")
    src = src.replace("(reg w lp)", "(regAfterReset w lp h0 o0)")
    src = src.replace("simp [regInv, Stage.state, reg]", "simp [regInv, Stage.state, regAfterReset, reg]")
    lines = []
    for ln in src.splitlines():
        if ln.startswith("theorem") and "AfterReset" in ln:
            ln = ln.replace("(w : Nat) (lp : Bool) ", "")
        lines.append(ln)
    src = "\n".join(lines) + "\n"
    for name in ["comb_outStable", "comb_stall", "comb_nonVacuous", "reg_outStable", "reg_stall", "reg_nonVacuous"]:
        src = re.sub(rf"\b{name} w lp\b", name, src)
    return src

a = (root / "StreamLib/Proofs/Blocks/AxisRegister.lean").read_text(encoding="utf-8")
s = (root / "StreamLib/Proofs/Blocks/SkidBuffer.lean").read_text(encoding="utf-8")
AX_CHECK = """
-- V-003: the seeded theorems have the intended types (every seed, every width).
namespace StreamLib.V003Check
open StreamLib AxisRegister
example (w : Nat) (d t : BitVec (w + 1)) : StreamContract (afterReset w d t) id 2 1 1 1 := V003Seeded.stage_contract
example (w : Nat) (d : BitVec (w + 1)) : (simpleAfterReset w d).Refines id := V003Seeded.simple_refines
example (w : Nat) (d : BitVec (w + 1)) : (simpleAfterReset w d).Capacity 1 := V003Seeded.simple_capacity
example (w : Nat) (d : BitVec (w + 1)) : (simpleAfterReset w d).NoSpurious := V003Seeded.simple_noSpurious
example (w : Nat) (d : BitVec (w + 1)) : (simpleAfterReset w d).OutStable := V003Seeded.simple_outStable
example (w : Nat) (d : BitVec (w + 1)) : (simpleAfterReset w d).LatencyBound 1 := V003Seeded.simple_latency
example (w : Nat) (d : BitVec (w + 1)) : (simpleAfterReset w d).AcceptBound 1 := V003Seeded.simple_accept
example (w : Nat) (d : BitVec (w + 1)) : (simpleAfterReset w d).NonVacuous := V003Seeded.simple_nonVacuous
example (w B : Nat) (d : BitVec (w + 1)) : ¬ (simpleAfterReset w d).StallBound B := V003Seeded.simple_noStallBound B
end StreamLib.V003Check
#print axioms StreamLib.AxisRegister.V003Seeded.stage_contract
#print axioms StreamLib.AxisRegister.V003Seeded.simple_latency
#print axioms StreamLib.AxisRegister.V003Seeded.simple_noStallBound
"""
SK_CHECK = """
-- V-003: the seeded theorems have the intended types (every seed, width, low-power flag).
namespace StreamLib.V003Check
open StreamLib SkidBuffer
example (w : Nat) (lp : Bool) (h : BitVec w) : StreamContract (combAfterReset w lp h) id 1 0 1 1 := V003Seeded.comb_contract
example (w : Nat) (lp : Bool) (h o : BitVec w) : StreamContract (regAfterReset w lp h o) id 2 1 1 1 := V003Seeded.reg_contract
end StreamLib.V003Check
#print axioms StreamLib.SkidBuffer.V003Seeded.comb_contract
#print axioms StreamLib.SkidBuffer.V003Seeded.reg_contract
"""
(out / "SeededAxisRegister.lean").write_text(axis(a) + AX_CHECK, encoding="utf-8")
(out / "SeededSkidBuffer.lean").write_text(skid(s) + SK_CHECK, encoding="utf-8")
print("wrote seeded copies")
