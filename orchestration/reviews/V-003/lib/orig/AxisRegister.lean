import StreamLib.Proofs.Blocks.Common
import StreamLib.Blocks.AxisRegister

namespace StreamLib.AxisRegister

open SmallBuffer

variable {w : Nat}

private def skidQueue (q : State w) : List (BitVec (w + 1)) :=
  (if q.valid then [q.data] else []) ++ (if q.tempValid then [q.tempData] else [])

private def skidInv (q : State w) : Prop :=
  q.tempValid = true → q.valid = true ∧ q.ready = false

private theorem skidInv_next (q : State w) (v : Bool) (d : BitVec (w + 1)) (r : Bool)
    (h : skidInv q) : skidInv (nextState q v d r) := by
  cases q with
  | mk ready valid data tempValid tempData =>
    simp only [skidInv, nextState] at *
    bool_cases ready, valid, tempValid, v, r

private theorem skidInv_state (e : Env (BitVec (w + 1))) (t : Nat) :
    skidInv ((stage w).state e t) := by
  induction t with
  | zero => simp [Stage.state, stage, skidInv]
  | succ t ih => exact skidInv_next _ _ _ _ ih

private theorem skidInStall (e : Env (BitVec (w + 1))) (t : Nat) :
    ((stage w).inChan e).stall t = (e.inValid t && !((stage w).state e t).ready) := rfl
private theorem skidOutStall (e : Env (BitVec (w + 1))) (t : Nat) :
    ((stage w).outChan e).stall t = (((stage w).state e t).valid && !e.outReady t) := rfl
private theorem skidNext (e : Env (BitVec (w + 1))) (t : Nat) :
    (stage w).state e (t + 1) = nextState ((stage w).state e t)
      (e.inValid t) (e.inData t) (e.outReady t) := rfl

private def skidRun (e : Env (BitVec (w + 1))) : Run (stage w) e 2 1 where
  queue := fun t => skidQueue ((stage w).state e t)
  empty := rfl
  step := by
    intro t
    have h := skidInv_state e t
    change skidQueue ((stage w).state e t) ++
      (if e.inValid t && ((stage w).state e t).ready then [e.inData t] else []) =
      (if ((stage w).state e t).valid && e.outReady t then [((stage w).state e t).data] else []) ++
      skidQueue (nextState ((stage w).state e t) (e.inValid t) (e.inData t) (e.outReady t))
    generalize (stage w).state e t = q at *
    cases q with
    | mk ready valid data tempValid tempData =>
      simp only [skidQueue, skidInv, nextState] at *
      generalize e.inValid t = v at *
      generalize e.outReady t = r at *
      bool_cases ready, valid, tempValid, v, r
  capacity := by
    intro t
    unfold skidQueue
    split <;> split <;> simp
  pending := by
    intro t hq
    have h := skidInv_state e t
    change ((stage w).state e t).valid = true
    cases hv : ((stage w).state e t).valid with
    | true => rfl
    | false =>
      have ht : ((stage w).state e t).tempValid = false := by
        cases ht : ((stage w).state e t).tempValid with
        | false => rfl
        | true =>
          have hv' := (h ht).1
          simp [hv] at hv'
      exact False.elim (hq (by simp [skidQueue, hv, ht]))
  latency := by
    intro t hf
    have h := skidInv_state e t
    change (e.inValid t && ((stage w).state e t).ready) = true at hf
    change (skidQueue ((stage w).state e t)).length + 1 ≤ 1 +
      (if ((stage w).state e t).valid && e.outReady t then 1 else 0) +
      (if ((stage w).state e t).valid && !e.outReady t then 1 else 0)
    generalize (stage w).state e t = q at *
    cases q with
    | mk ready valid data tempValid tempData =>
      simp only [skidQueue, skidInv] at *
      generalize e.inValid t = v at *
      generalize e.outReady t = r at *
      bool_cases ready, valid, tempValid, v, r
  accept := by
    intro t hi ho
    have h := skidInv_state e t
    change ((stage w).state e (t + 1)).ready = true
    simp only [skidInStall, skidOutStall, skidNext] at *
    generalize (stage w).state e t = q at *
    cases q with
    | mk ready valid data tempValid tempData =>
      simp only [skidInv, nextState] at *
      generalize e.inValid t = v at *
      generalize e.outReady t = r at *
      bool_cases ready, valid, tempValid, v, r

theorem stage_outStable (w : Nat) : (stage w).OutStable := by
  intro e _ t hs
  change ((stage w).state e (t + 1)).valid = true ∧
    ((stage w).state e (t + 1)).data = ((stage w).state e t).data
  simp only [skidOutStall, skidNext] at *
  generalize (stage w).state e t = q at *
  cases q with
  | mk ready valid data tempValid tempData =>
    simp only [nextState] at *
    generalize e.inValid t = v at *
    generalize e.outReady t = r at *
    bool_cases ready, valid, tempValid, v, r

theorem stage_stall (w : Nat) : (stage w).StallBound 1 := by
  apply stall_of_potential (fun e t => if ((stage w).state e t).ready then 0 else 1)
  · intro e _ t
    split <;> simp
  · intro e _ t
    have h := skidInv_state e t
    change (if e.inValid t && !((stage w).state e t).ready then 1 else 0) +
      (if (nextState ((stage w).state e t) (e.inValid t) (e.inData t) (e.outReady t)).ready then 0 else 1) ≤
      (if ((stage w).state e t).valid && !e.outReady t then 1 else 0) +
      (if ((stage w).state e t).ready then 0 else 1)
    generalize (stage w).state e t = q at *
    cases q with
    | mk ready valid data tempValid tempData =>
      simp only [skidInv, nextState] at *
      generalize e.inValid t = v at *
      generalize e.outReady t = r at *
      bool_cases ready, valid, tempValid, v, r

theorem stage_nonVacuous (w : Nat) : (stage w).NonVacuous :=
  nonVacuous 0 (accept (fun e _ => skidRun e)) (latency (fun e _ => skidRun e))

theorem stage_contract (w : Nat) : StreamContract (stage w) id 2 1 1 1 where
  refines := refines (fun e _ => skidRun e)
  capacity := capacity (fun e _ => skidRun e)
  outStable := stage_outStable w
  latency := latency (fun e _ => skidRun e)
  accept := accept (fun e _ => skidRun e)
  stall := stage_stall w
  nonVacuous := stage_nonVacuous w

private def simpleQueue (q : SimpleState w) : List (BitVec (w + 1)) :=
  if q.valid then [q.data] else []

private def simpleInv (q : SimpleState w) : Prop :=
  q.valid = true → q.ready = false

private theorem simpleInStall (e : Env (BitVec (w + 1))) (t : Nat) :
    ((simple w).inChan e).stall t = (e.inValid t && !((simple w).state e t).ready) := rfl
private theorem simpleOutStall (e : Env (BitVec (w + 1))) (t : Nat) :
    ((simple w).outChan e).stall t = (((simple w).state e t).valid && !e.outReady t) := rfl
private theorem simpleNext_eq (e : Env (BitVec (w + 1))) (t : Nat) :
    (simple w).state e (t + 1) = simpleNext ((simple w).state e t)
      (e.inValid t) (e.inData t) (e.outReady t) := rfl

private theorem simpleInv_state (e : Env (BitVec (w + 1))) (t : Nat) :
    simpleInv ((simple w).state e t) := by
  induction t with
  | zero => simp [Stage.state, simple, simpleInv]
  | succ t ih =>
    rw [simpleNext_eq]
    generalize (simple w).state e t = q
    cases q with
    | mk ready valid data =>
      simp only [simpleNext, simpleInv]
      cases hv : e.inValid t <;> cases hr : e.outReady t <;> simp_all <;> bool_cases ready, valid

private def simpleRun (e : Env (BitVec (w + 1))) : Run (simple w) e 1 1 where
  queue := fun t => simpleQueue ((simple w).state e t)
  empty := rfl
  step := by
    intro t
    have h := simpleInv_state e t
    change simpleQueue ((simple w).state e t) ++
      (if e.inValid t && ((simple w).state e t).ready then [e.inData t] else []) =
      (if ((simple w).state e t).valid && e.outReady t then [((simple w).state e t).data] else []) ++
      simpleQueue (simpleNext ((simple w).state e t) (e.inValid t) (e.inData t) (e.outReady t))
    cases hqstate : (simple w).state e t with
    | mk ready valid data =>
      simp only [simpleQueue, simpleInv, simpleNext] at *
      cases hv : e.inValid t <;> cases hr : e.outReady t <;> simp_all <;> bool_cases ready, valid
  capacity := by
    intro t
    unfold simpleQueue
    split <;> simp
  pending := by
    intro t hq
    change ((simple w).state e t).valid = true
    unfold simpleQueue at hq
    cases hv : ((simple w).state e t).valid <;> simp_all
  latency := by
    intro t hf
    have h := simpleInv_state e t
    change (e.inValid t && ((simple w).state e t).ready) = true at hf
    change (simpleQueue ((simple w).state e t)).length + 1 ≤ 1 +
      (if ((simple w).state e t).valid && e.outReady t then 1 else 0) +
      (if ((simple w).state e t).valid && !e.outReady t then 1 else 0)
    cases hqstate : (simple w).state e t with
    | mk ready valid data =>
      simp only [simpleQueue, simpleInv] at *
      cases hv : e.inValid t <;> cases hr : e.outReady t <;> simp_all <;> bool_cases ready, valid
  accept := by
    intro t hi ho
    have h := simpleInv_state e t
    change ((simple w).state e (t + 1)).ready = true
    simp only [simpleInStall, simpleOutStall, simpleNext_eq] at *
    cases hqstate : (simple w).state e t with
    | mk ready valid data =>
      simp only [simpleInv, simpleNext] at *
      cases hv : e.inValid t <;> cases hr : e.outReady t <;> simp_all <;> bool_cases ready, valid

theorem simple_refines (w : Nat) : (simple w).Refines id :=
  refines (fun e _ => simpleRun e)

theorem simple_capacity (w : Nat) : (simple w).Capacity 1 :=
  capacity (fun e _ => simpleRun e)

theorem simple_noSpurious (w : Nat) : (simple w).NoSpurious :=
  noSpurious (fun e _ => simpleRun e)

theorem simple_outStable (w : Nat) : (simple w).OutStable := by
  intro e _ t hs
  have h := simpleInv_state e t
  change ((simple w).state e (t + 1)).valid = true ∧
    ((simple w).state e (t + 1)).data = ((simple w).state e t).data
  simp only [simpleOutStall, simpleNext_eq] at *
  cases hqstate : (simple w).state e t with
  | mk ready valid data =>
    simp only [simpleInv, simpleNext] at *
    cases hv : e.inValid t <;> cases hr : e.outReady t <;> simp_all <;> bool_cases ready, valid

theorem simple_latency (w : Nat) : (simple w).LatencyBound 1 :=
  latency (fun e _ => simpleRun e)

theorem simple_accept (w : Nat) : (simple w).AcceptBound 1 :=
  accept (fun e _ => simpleRun e)

theorem simple_nonVacuous (w : Nat) : (simple w).NonVacuous :=
  nonVacuous 0 (simple_accept w) (simple_latency w)

/-- A continuous source and an always-ready sink expose the recurring bubble. -/
theorem simple_noStallBound (w B : Nat) : ¬ (simple w).StallBound B := by
  let e : Env (BitVec (w + 1)) := ⟨fun _ => true, fun _ => 0, fun _ => true⟩
  have he : (simple w).Admissible e := fun _ _ => ⟨rfl, rfl⟩
  have hr : ∀ t, ((simple w).state e (t + 1)).ready =
      !((simple w).state e t).ready := by
    intro t
    rw [simpleNext_eq]
    simp [simpleNext, e]
  have hin : ∀ t, ((simple w).inChan e).stall t = !((simple w).state e t).ready := by
    intro t
    simp [simpleInStall, e]
  have hout : ∀ t, ((simple w).outChan e).stallCount t = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Chan.stallCount, ih]
      simp [simpleOutStall, e]
  have hpairs : ∀ n, ((simple w).inChan e).stallCount (2 * n) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      rw [Chan.stallCount, Chan.stallCount, ih, hin, hin, hr]
      bool_cases ((simple w).state e (2 * n)).ready
  intro h
  have hb := h e he 0 (2 * (B + 1))
  simp [Chan.stalls, Chan.stallCount, hout, hpairs] at hb
  omega

private theorem bypass_channels (w : Nat) (e : Env (BitVec (w + 1))) :
    (bypass w).inChan e = (bypass w).outChan e := rfl

theorem bypass_accept (w : Nat) : (bypass w).AcceptBound 0 := by
  apply Stage.accept_of_window
  intro e he t hv n hno
  rw [← bypass_channels w e]
  have hall : ∀ m, m ≤ n → ((bypass w).inChan e).stalls t (t + m) = m := by
    intro m hm
    induction m with
    | zero => simp [Chan.stalls]
    | succ m ih =>
      have hv' := (((bypass w).inChan e).sourceStable_burst he
        (show ((bypass w).inChan e).valid t = true from hv) (u := t + n)
        hno (t + m) (by omega) (by omega)).1
      have hf := hno (t + m) (by omega) (by omega)
      have hs : ((bypass w).inChan e).stall (t + m) = true := by
        simp [Chan.fire, hv'] at hf
        simp [Chan.stall, hv', hf]
      change ((bypass w).inChan e).stalls t (t + m + 1) = m + 1
      rw [Chan.stalls_succ _ (by omega), ih (by omega), hs]
      rfl
  simp [hall n (Nat.le_refl _)]

theorem bypass_nonVacuous (w : Nat) : (bypass w).NonVacuous := by
  let e : Env (BitVec (w + 1)) := ⟨fun _ => true, fun _ => 0, fun _ => true⟩
  exact ⟨e, fun _ _ => ⟨rfl, rfl⟩, 0, 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem bypass_contract (w : Nat) : StreamContract (bypass w) id 0 0 0 0 where
  refines := by
    intro e _ t
    rw [bypass_channels w e]
    exact List.prefix_refl _
  capacity := Stage.capacity0_of_fire (fun _ _ h => h)
  outStable := fun _ h => h
  latency := Stage.latency0_of_fire (fun _ _ h => h)
  accept := bypass_accept w
  stall := by
    intro e _ a b
    rw [bypass_channels w e, Nat.zero_add]
    exact Nat.le_refl _
  nonVacuous := bypass_nonVacuous w

end StreamLib.AxisRegister
