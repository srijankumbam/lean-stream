import StreamLib.Proofs.Blocks.Common
import StreamLib.Blocks.SkidBuffer

namespace StreamLib.SkidBuffer

open SmallBuffer

/-! Every block contract below is proved for the seeded post-reset stage (`combAfterReset`,
`regAfterReset`): valid bits cleared by reset, payload registers holding arbitrary values unless
low-power mode clears them (PROOF_PLAN ground rule, V-002 V2-1). The canonical-name theorems at the
end are the zero-seed corollaries, kept for existing users. -/

variable {w : Nat} {lp : Bool} {h0 o0 : BitVec w}

private def combQueue (q : CombState w) : List (BitVec w) :=
  if q.heldValid then [q.heldData] else []

private theorem combInStall (e : Env (BitVec w)) (t : Nat) :
    ((combAfterReset w lp h0).inChan e).stall t = (e.inValid t && ((combAfterReset w lp h0).state e t).heldValid) := by
  change (e.inValid t && !!((combAfterReset w lp h0).state e t).heldValid) = _
  simp

private theorem combOutStall (e : Env (BitVec w)) (t : Nat) :
    ((combAfterReset w lp h0).outChan e).stall t =
      ((e.inValid t || ((combAfterReset w lp h0).state e t).heldValid) && !e.outReady t) := rfl

private def combRun (e : Env (BitVec w)) : Run (combAfterReset w lp h0) e 1 0 where
  queue := fun t => combQueue ((combAfterReset w lp h0).state e t)
  empty := rfl
  step := by
    intro t
    let q := (combAfterReset w lp h0).state e t
    change combQueue q ++ (if e.inValid t && !q.heldValid then [e.inData t] else []) =
      (if (combFwd lp q (e.inValid t) (e.inData t)).1 && e.outReady t
        then [(combFwd lp q (e.inValid t) (e.inData t)).2] else []) ++
      combQueue (combNext lp q (e.inValid t) (e.inData t) (e.outReady t))
    generalize q = q'
    cases q' with
    | mk heldValid heldData =>
      generalize e.inValid t = v
      generalize e.outReady t = r
      simp only [combQueue, combFwd, combNext]
      bool_cases lp, heldValid, v, r
  capacity := by
    intro t
    unfold combQueue
    split <;> simp
  pending := by
    intro t h
    let q := (combAfterReset w lp h0).state e t
    change combQueue q ≠ [] at h
    change (e.inValid t || q.heldValid) = true
    cases hv : q.heldValid <;> simp_all [combQueue]
  latency := by
    intro t hf
    let q := (combAfterReset w lp h0).state e t
    change (e.inValid t && !q.heldValid) = true at hf
    change (combQueue q).length + 1 ≤ 0 +
      (if (e.inValid t || q.heldValid) && e.outReady t then 1 else 0) +
      (if (e.inValid t || q.heldValid) && !e.outReady t then 1 else 0)
    generalize q = q' at *
    cases q' with
    | mk heldValid heldData =>
      generalize e.inValid t = v at *
      generalize e.outReady t = r at *
      simp only [combQueue] at *
      bool_cases heldValid, v, r
  accept := by
    intro t hi ho
    let q := (combAfterReset w lp h0).state e t
    rw [combInStall] at hi
    rw [combOutStall] at ho
    change (e.inValid t && q.heldValid) = true at hi
    change ((e.inValid t || q.heldValid) && !e.outReady t) = false at ho
    change !(combNext lp q (e.inValid t) (e.inData t) (e.outReady t)).heldValid = true
    generalize q = q' at *
    cases q' with
    | mk heldValid heldData =>
      generalize e.inValid t = v at *
      generalize e.outReady t = r at *
      simp only [combNext, combFwd] at *
      bool_cases lp, heldValid, v, r

theorem comb_outStable_seeded (w : Nat) (lp : Bool) (h0 : BitVec w) : (combAfterReset w lp h0).OutStable := by
  intro e _ t hs
  let q := (combAfterReset w lp h0).state e t
  rw [combOutStall] at hs
  change ((e.inValid t || q.heldValid) && !e.outReady t) = true at hs
  change (combFwd lp (combNext lp q (e.inValid t) (e.inData t) (e.outReady t))
    (e.inValid (t + 1)) (e.inData (t + 1))).1 = true ∧
    (combFwd lp (combNext lp q (e.inValid t) (e.inData t) (e.outReady t))
      (e.inValid (t + 1)) (e.inData (t + 1))).2 =
      (combFwd lp q (e.inValid t) (e.inData t)).2
  generalize q = q' at *
  cases q' with
  | mk heldValid heldData =>
    generalize e.inValid t = v at *
    generalize e.outReady t = r at *
    simp only [combNext, combFwd] at *
    bool_cases lp, heldValid, v, r

theorem comb_stall_seeded (w : Nat) (lp : Bool) (h0 : BitVec w) : (combAfterReset w lp h0).StallBound 1 := by
  apply stall_of_potential (fun e t => if ((combAfterReset w lp h0).state e t).heldValid then 1 else 0)
  · intro e _ t
    split <;> simp
  · intro e _ t
    let q := (combAfterReset w lp h0).state e t
    change (if e.inValid t && !!q.heldValid then 1 else 0) +
      (if (combNext lp q (e.inValid t) (e.inData t) (e.outReady t)).heldValid then 1 else 0) ≤
      (if (e.inValid t || q.heldValid) && !e.outReady t then 1 else 0) +
      (if q.heldValid then 1 else 0)
    generalize q = q'
    cases q' with
    | mk heldValid heldData =>
      generalize e.inValid t = v
      generalize e.outReady t = r
      simp only [combNext, combFwd]
      bool_cases lp, heldValid, v, r

theorem comb_nonVacuous_seeded (w : Nat) (lp : Bool) (h0 : BitVec w) : (combAfterReset w lp h0).NonVacuous :=
  nonVacuous 0 (accept (fun e _ => combRun e)) (latency (fun e _ => combRun e))

theorem comb_contract_seeded (w : Nat) (lp : Bool) (h0 : BitVec w) : StreamContract (combAfterReset w lp h0) id 1 0 1 1 where
  refines := refines (fun e _ => combRun e)
  capacity := capacity (fun e _ => combRun e)
  outStable := comb_outStable_seeded w lp h0
  latency := latency (fun e _ => combRun e)
  accept := accept (fun e _ => combRun e)
  stall := comb_stall_seeded w lp h0
  nonVacuous := comb_nonVacuous_seeded w lp h0

private def regQueue (q : RegState w) : List (BitVec w) :=
  (if q.valid then [q.data] else []) ++ (if q.heldValid then [q.heldData] else [])

private def regInv (q : RegState w) : Prop :=
  q.heldValid = true → q.valid = true

private theorem regInv_next (q : RegState w) (v : Bool) (d : BitVec w) (r : Bool)
    (h : regInv q) : regInv (regNext lp q v d r) := by
  cases q with
  | mk heldValid heldData valid data =>
    simp only [regInv, regNext] at *
    bool_cases lp, heldValid, valid, v, r

private theorem regInv_state (e : Env (BitVec w)) (t : Nat) :
    regInv ((regAfterReset w lp h0 o0).state e t) := by
  induction t with
  | zero => simp [regInv, Stage.state, regAfterReset, reg]
  | succ t ih => exact regInv_next _ _ _ _ ih

private def regRun (e : Env (BitVec w)) : Run (regAfterReset w lp h0 o0) e 2 1 where
  queue := fun t => regQueue ((regAfterReset w lp h0 o0).state e t)
  empty := rfl
  step := by
    intro t
    let q := (regAfterReset w lp h0 o0).state e t
    have h : regInv q := regInv_state e t
    change regQueue q ++ (if e.inValid t && !q.heldValid then [e.inData t] else []) =
      (if q.valid && e.outReady t then [q.data] else []) ++
      regQueue (regNext lp q (e.inValid t) (e.inData t) (e.outReady t))
    generalize q = q' at *
    cases q' with
    | mk heldValid heldData valid data =>
      generalize e.inValid t = v at *
      generalize e.outReady t = r at *
      simp only [regInv, regQueue, regNext] at *
      bool_cases lp, heldValid, valid, v, r
  capacity := by
    intro t
    unfold regQueue
    split <;> split <;> simp
  pending := by
    intro t hq
    let q := (regAfterReset w lp h0 o0).state e t
    have h : regInv q := regInv_state e t
    change regQueue q ≠ [] at hq
    change q.valid = true
    cases hv : q.valid with
    | true => rfl
    | false =>
      have hh : q.heldValid = false := by
        cases hh : q.heldValid with
        | false => rfl
        | true =>
          have hv' := h hh
          simp [hv] at hv'
      exact False.elim (hq (by simp [regQueue, hv, hh]))
  latency := by
    intro t hf
    let q := (regAfterReset w lp h0 o0).state e t
    have h : regInv q := regInv_state e t
    change (e.inValid t && !q.heldValid) = true at hf
    change (regQueue q).length + 1 ≤ 1 + (if q.valid && e.outReady t then 1 else 0) +
      (if q.valid && !e.outReady t then 1 else 0)
    generalize q = q' at *
    cases q' with
    | mk heldValid heldData valid data =>
      generalize e.inValid t = v at *
      generalize e.outReady t = r at *
      simp only [regInv, regQueue] at *
      bool_cases heldValid, valid, v, r
  accept := by
    intro t hi ho
    let q := (regAfterReset w lp h0 o0).state e t
    have h : regInv q := regInv_state e t
    change (e.inValid t && !!q.heldValid) = true at hi
    change (q.valid && !e.outReady t) = false at ho
    change !(regNext lp q (e.inValid t) (e.inData t) (e.outReady t)).heldValid = true
    generalize q = q' at *
    cases q' with
    | mk heldValid heldData valid data =>
      generalize e.inValid t = v at *
      generalize e.outReady t = r at *
      simp only [regInv, regNext] at *
      bool_cases lp, heldValid, valid, v, r

theorem reg_outStable_seeded (w : Nat) (lp : Bool) (h0 o0 : BitVec w) : (regAfterReset w lp h0 o0).OutStable := by
  intro e _ t hs
  let q := (regAfterReset w lp h0 o0).state e t
  change (q.valid && !e.outReady t) = true at hs
  change (regNext lp q (e.inValid t) (e.inData t) (e.outReady t)).valid = true ∧
    (regNext lp q (e.inValid t) (e.inData t) (e.outReady t)).data = q.data
  generalize q = q' at *
  cases q' with
  | mk heldValid heldData valid data =>
    generalize e.inValid t = v at *
    generalize e.outReady t = r at *
    simp only [regNext] at *
    bool_cases lp, heldValid, valid, v, r

theorem reg_stall_seeded (w : Nat) (lp : Bool) (h0 o0 : BitVec w) : (regAfterReset w lp h0 o0).StallBound 1 := by
  apply stall_of_potential (fun e t => if ((regAfterReset w lp h0 o0).state e t).heldValid then 1 else 0)
  · intro e _ t
    split <;> simp
  · intro e _ t
    let q := (regAfterReset w lp h0 o0).state e t
    have h : regInv q := regInv_state e t
    change (if e.inValid t && !!q.heldValid then 1 else 0) +
      (if (regNext lp q (e.inValid t) (e.inData t) (e.outReady t)).heldValid then 1 else 0) ≤
      (if q.valid && !e.outReady t then 1 else 0) + (if q.heldValid then 1 else 0)
    generalize q = q' at *
    cases q' with
    | mk heldValid heldData valid data =>
      generalize e.inValid t = v at *
      generalize e.outReady t = r at *
      simp only [regInv, regNext] at *
      bool_cases lp, heldValid, valid, v, r

theorem reg_nonVacuous_seeded (w : Nat) (lp : Bool) (h0 o0 : BitVec w) : (regAfterReset w lp h0 o0).NonVacuous :=
  nonVacuous 0 (accept (fun e _ => regRun e)) (latency (fun e _ => regRun e))

theorem reg_contract_seeded (w : Nat) (lp : Bool) (h0 o0 : BitVec w) : StreamContract (regAfterReset w lp h0 o0) id 2 1 1 1 where
  refines := refines (fun e _ => regRun e)
  capacity := capacity (fun e _ => regRun e)
  outStable := reg_outStable_seeded w lp h0 o0
  latency := latency (fun e _ => regRun e)
  accept := accept (fun e _ => regRun e)
  stall := reg_stall_seeded w lp h0 o0
  nonVacuous := reg_nonVacuous_seeded w lp h0 o0

/-! Canonical (zero-seed) stages: one-line corollaries of the seeded theorems. -/

private theorem comb_eq_seeded (w : Nat) (lp : Bool) : comb w lp = combAfterReset w lp 0 := by
  cases lp <;> rfl
private theorem reg_eq_seeded (w : Nat) (lp : Bool) : reg w lp = regAfterReset w lp 0 0 := by
  cases lp <;> rfl

theorem comb_outStable (w : Nat) (lp : Bool) : (comb w lp).OutStable := by rw [comb_eq_seeded]; exact comb_outStable_seeded w lp 0
theorem comb_stall (w : Nat) (lp : Bool) : (comb w lp).StallBound 1 := by rw [comb_eq_seeded]; exact comb_stall_seeded w lp 0
theorem comb_nonVacuous (w : Nat) (lp : Bool) : (comb w lp).NonVacuous := by rw [comb_eq_seeded]; exact comb_nonVacuous_seeded w lp 0
theorem comb_contract (w : Nat) (lp : Bool) : StreamContract (comb w lp) id 1 0 1 1 := by rw [comb_eq_seeded]; exact comb_contract_seeded w lp 0
theorem reg_outStable (w : Nat) (lp : Bool) : (reg w lp).OutStable := by rw [reg_eq_seeded]; exact reg_outStable_seeded w lp 0 0
theorem reg_stall (w : Nat) (lp : Bool) : (reg w lp).StallBound 1 := by rw [reg_eq_seeded]; exact reg_stall_seeded w lp 0 0
theorem reg_nonVacuous (w : Nat) (lp : Bool) : (reg w lp).NonVacuous := by rw [reg_eq_seeded]; exact reg_nonVacuous_seeded w lp 0 0
theorem reg_contract (w : Nat) (lp : Bool) : StreamContract (reg w lp) id 2 1 1 1 := by rw [reg_eq_seeded]; exact reg_contract_seeded w lp 0 0

end StreamLib.SkidBuffer
