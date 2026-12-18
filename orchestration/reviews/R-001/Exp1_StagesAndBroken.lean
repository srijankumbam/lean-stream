/-
Experiment 1: Real vs broken stages against StreamLib.Spec.Contracts.
Tests:
  1. dropStage satisfies Refines, Capacity 0, OutStable, AcceptBound 1,
     and FAILS LatencyBound for any L.
  2. neverAcceptStage satisfies Refines, Capacity 0, OutStable, LatencyBound L (vacuously!),
     and FAILS AcceptBound for any A.
  3. Off-by-one bug in LatencyBound and AcceptBound (`stalls t T` excludes cycle `T`):
     - wire FAILS AcceptBound 0
     - skidComb (OPT_OUTREG=0) FAILS LatencyBound 0
     - simpleReg (REG_TYPE=1) FAILS LatencyBound 1
     - skidReg (OPT_OUTREG=1) FAILS LatencyBound 1
-/
import StreamLib.Spec.Contracts

open StreamLib
open StreamLib.Chan
open StreamLib.Stage

namespace R001.Exp1

/-! ### Stage models -/

/-- Combinational wire / bypass (`axis_register` REG_TYPE=0, `skidbuffer` OPT_PASSTHROUGH=1). -/
def wireStage (α : Type) : Stage Unit α α where
  init := ()
  fwd _ v d := (v, d)
  bwd _ _ _ r := r
  next _ _ _ _ := ()

/-- Simple 1-entry register with bubble cycles (`axis_register` REG_TYPE=1, post-reset).
State: `(s_ready_reg, out_valid_reg, out_data_reg)`. -/
def simpleReg {α : Type} (d0 : α) : Stage (Bool × Bool × α) α α where
  init := (false, false, d0)
  fwd st _ _ := (st.2.1, st.2.2)
  bwd st _ _ _ := st.1
  next st inV inD outR :=
    let outVNext :=
      if st.1 then inV
      else if outR then false
      else st.2.1
    let outDNext := if st.1 then inD else st.2.2
    let inRNext := !outVNext
    (inRNext, outVNext, outDNext)

/-- Registered-output skid buffer (`skidbuffer.v` OPT_OUTREG=1, post-reset `o_ready = 1`).
State: `(r_valid, r_data, o_valid, o_data)`. -/
def skidReg {α : Type} (d0 : α) : Stage (Bool × α × Bool × α) α α where
  init := (false, d0, false, d0)
  fwd st _ _ := (st.2.2.1, st.2.2.2)
  bwd st _ _ _ := !st.1
  next st inV inD outR :=
    let rV := st.1
    let rD := st.2.1
    let oV := st.2.2.1
    let oD := st.2.2.2
    let oReady := !rV
    let rVNext :=
      if (inV && oReady) && (oV && !outR) then true
      else if outR then false
      else rV
    let rDNext := if oReady then inD else rD
    let oVNext := if !oV || outR then (inV || rV) else oV
    let oDNext :=
      if !oV || outR then (if rV then rD else inD)
      else oD
    (rVNext, rDNext, oVNext, oDNext)

/-- Combinational-output skid buffer (`skidbuffer.v` OPT_OUTREG=0).
State: `(r_valid, r_data)`. -/
def skidComb {α : Type} (d0 : α) : Stage (Bool × α) α α where
  init := (false, d0)
  fwd st inV inD := (inV || st.1, if st.1 then st.2 else inD)
  bwd st _ _ _ := !st.1
  next st inV inD outR :=
    let rV := st.1
    let rD := st.2
    let oReady := !rV
    let oV := inV || rV
    let rVNext :=
      if (inV && oReady) && (oV && !outR) then true
      else if outR then false
      else rV
    let rDNext := if oReady then inD else rD
    (rVNext, rDNext)

/-- Broken stage 1: accepts everything, drops everything (never asserts outValid). -/
def dropStage {α : Type} (d0 : α) : Stage Unit α α where
  init := ()
  fwd _ _ _ := (false, d0)
  bwd _ _ _ _ := true
  next _ _ _ _ := ()

/-- Broken stage 2: never accepts anything, never outputs anything. -/
def neverAcceptStage {α : Type} (d0 : α) : Stage Unit α α where
  init := ()
  fwd _ _ _ := (false, d0)
  bwd _ _ _ _ := false
  next _ _ _ _ := ()

/-! ### Helpers -/

def constEnv {α : Type} (v : Bool) (d : α) (r : Bool) : Env α where
  inValid := fun _ => v
  inData := fun _ => d
  outReady := fun _ => r

theorem constData_admissible {σ α β : Type} (s : Stage σ α β)
    (v : Nat → Bool) (d : α) (r : Nat → Bool) (hv : ∀ t, v t = true) :
    s.Admissible { inValid := v, inData := fun _ => d, outReady := r } := by
  intro t _
  simp [Stage.inChan, hv]

theorem count_mono {α : Type} (c : Chan α) {a b : Nat} (hab : a ≤ b) :
    c.count a ≤ c.count b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (Nat.lt_succ_iff.mp hlt)
      simp only [Chan.count]
      omega

/-! ### 1. Broken stages vs contracts -/

theorem dropStage_out_transfers_nil (d0 : Nat) (e : Env Nat) (t : Nat) :
    ((dropStage d0).outChan e).transfers t = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Chan.transfers, ih]
    simp [Stage.outChan, dropStage, Chan.fire]

theorem dropStage_out_count_zero (d0 : Nat) (e : Env Nat) (t : Nat) :
    ((dropStage d0).outChan e).count t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Chan.count, ih]
    simp [Stage.outChan, dropStage, Chan.fire]

theorem dropStage_out_stallCount_zero (d0 : Nat) (e : Env Nat) (t : Nat) :
    ((dropStage d0).outChan e).stallCount t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Chan.stallCount, ih]
    simp [Stage.outChan, dropStage, Chan.stall]

theorem dropStage_refines (d0 : Nat) : (dropStage d0).Refines id := by
  intro e _ t
  rw [dropStage_out_transfers_nil]
  exact List.nil_prefix

theorem dropStage_fails_capacity (d0 n : Nat) : ¬ (dropStage d0).Capacity n := by
  intro hC
  let e := constEnv true d0 true
  have hadm : (dropStage d0).Admissible e := constData_admissible _ _ _ _ (fun _ => rfl)
  have hle := hC e hadm (n + 1)
  have hin : ∀ t, ((dropStage d0).inChan e).count t = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Chan.count, ih]
      simp [Stage.inChan, dropStage, Chan.fire, e, constEnv]
  rw [hin, dropStage_out_count_zero] at hle
  omega

theorem dropStage_outStable (d0 : Nat) : (dropStage d0).OutStable := by
  intro e _ t hstall
  simp [Chan.stall, Stage.outChan, dropStage] at hstall

theorem dropStage_acceptBound (d0 : Nat) : (dropStage d0).AcceptBound 1 := by
  intro e _ t hv T hT
  have hfire : ((dropStage d0).inChan e).fire t = true := by
    simp [Chan.fire, Stage.inChan, dropStage, hv]
  have hcnt : ((dropStage d0).inChan e).count (t + 1) = ((dropStage d0).inChan e).count t + 1 := by
    simp [Chan.count, hfire]
  have hle : ((dropStage d0).inChan e).count (t + 1) ≤ ((dropStage d0).inChan e).count (T + 1) :=
    count_mono _ (by omega)
  omega

theorem dropStage_fails_latency (d0 L : Nat) : ¬ (dropStage d0).LatencyBound L := by
  intro hL
  let e := constEnv true d0 true
  have hadm : (dropStage d0).Admissible e := constData_admissible _ _ _ _ (fun _ => rfl)
  have htr : ((dropStage d0).inChan e).TransferAt 0 0 := by
    constructor <;> simp [Chan.fire, Chan.count, Stage.inChan, dropStage, e, constEnv]
  have hst0 : ((dropStage d0).outChan e).stalls 0 L = 0 := by
    simp [Chan.stalls, dropStage_out_stallCount_zero]
  have hlt := hL e hadm 0 0 htr L (by omega)
  rw [dropStage_out_count_zero] at hlt
  omega

theorem neverAccept_out_transfers_nil (d0 : Nat) (e : Env Nat) (t : Nat) :
    ((neverAcceptStage d0).outChan e).transfers t = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Chan.transfers, ih]
    simp [Stage.outChan, neverAcceptStage, Chan.fire]

theorem neverAccept_out_count_zero (d0 : Nat) (e : Env Nat) (t : Nat) :
    ((neverAcceptStage d0).outChan e).count t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Chan.count, ih]
    simp [Stage.outChan, neverAcceptStage, Chan.fire]

theorem neverAccept_in_count_zero (d0 : Nat) (e : Env Nat) (t : Nat) :
    ((neverAcceptStage d0).inChan e).count t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Chan.count, ih]
    simp [Stage.inChan, neverAcceptStage, Chan.fire]

theorem neverAccept_out_stallCount_zero (d0 : Nat) (e : Env Nat) (t : Nat) :
    ((neverAcceptStage d0).outChan e).stallCount t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Chan.stallCount, ih]
    simp [Stage.outChan, neverAcceptStage, Chan.stall]

theorem neverAccept_refines (d0 : Nat) : (neverAcceptStage d0).Refines id := by
  intro e _ t
  rw [neverAccept_out_transfers_nil]
  exact List.nil_prefix

theorem neverAccept_capacity (d0 : Nat) : (neverAcceptStage d0).Capacity 0 := by
  intro e _ t
  rw [neverAccept_in_count_zero, neverAccept_out_count_zero]
  omega

theorem neverAccept_outStable (d0 : Nat) : (neverAcceptStage d0).OutStable := by
  intro e _ t hst
  simp [Chan.stall, Stage.outChan, neverAcceptStage] at hst

theorem neverAccept_latency (d0 L : Nat) : (neverAcceptStage d0).LatencyBound L := by
  intro e _ k tIn htr
  simp [Chan.TransferAt, Chan.fire, Stage.inChan, neverAcceptStage] at htr

theorem neverAccept_fails_accept (d0 A : Nat) : ¬ (neverAcceptStage d0).AcceptBound A := by
  intro hA
  let e := constEnv true d0 true
  have hadm : (neverAcceptStage d0).Admissible e := constData_admissible _ _ _ _ (fun _ => rfl)
  have hst : ((neverAcceptStage d0).outChan e).stalls 0 A = 0 := by
    simp [Chan.stalls, neverAccept_out_stallCount_zero]
  have hlt := hA e hadm 0 rfl A (by omega)
  simp [neverAccept_in_count_zero] at hlt

/-! ### 2. Off-by-one bug in LatencyBound and AcceptBound (`stalls t T` excludes cycle `T`) -/

theorem wire_fails_accept0 : ¬ (wireStage Nat).AcceptBound 0 := by
  intro hA
  let e : Env Nat := constEnv true 42 false
  have hadm : (wireStage Nat).Admissible e := constData_admissible _ _ _ _ (fun _ => rfl)
  have hst : ((wireStage Nat).outChan e).stalls 0 0 = 0 := by simp [Chan.stalls]
  have hlt := hA e hadm 0 rfl 0 (by omega)
  simp [Chan.count, Chan.fire, Stage.inChan, wireStage, e, constEnv] at hlt

theorem skidComb_fails_latency0 : ¬ (skidComb 0).LatencyBound 0 := by
  intro hL
  let e : Env Nat := {
    inValid := fun _ => true
    inData  := fun _ => 7
    outReady := fun t => if t == 0 then false else true
  }
  have hadm : (skidComb 0).Admissible e := constData_admissible _ _ _ _ (fun _ => rfl)
  have htr : ((skidComb 0).inChan e).TransferAt 0 0 := by
    constructor <;> simp [Chan.fire, Chan.count, Stage.inChan, Stage.state, skidComb, e]
  have hlt := hL e hadm 0 0 htr 0 (by simp [Chan.stalls])
  simp [Chan.count, Chan.fire, Stage.outChan, skidComb, e] at hlt

theorem simpleReg_fails_latency1 : ¬ (simpleReg 0).LatencyBound 1 := by
  intro hL
  let e : Env Nat := {
    inValid  := fun _ => true
    inData   := fun _ => 9
    outReady := fun t => if t == 2 then false else true
  }
  have hadm : (simpleReg 0).Admissible e := constData_admissible _ _ _ _ (fun _ => rfl)
  have htr : ((simpleReg 0).inChan e).TransferAt 0 1 := by
    constructor <;> decide
  have hst : ((simpleReg 0).outChan e).stalls 1 2 = 0 := by decide
  have hlt := hL e hadm 0 1 htr 2 (by omega)
  have hcnt : ((simpleReg 0).outChan e).count (2 + 1) = 0 := by decide
  omega

theorem skidReg_fails_latency1 : ¬ (skidReg 0).LatencyBound 1 := by
  intro hL
  let e : Env Nat := {
    inValid  := fun _ => true
    inData   := fun _ => 9
    outReady := fun t => if t == 1 then false else true
  }
  have hadm : (skidReg 0).Admissible e := constData_admissible _ _ _ _ (fun _ => rfl)
  have htr : ((skidReg 0).inChan e).TransferAt 0 0 := by
    constructor <;> decide
  have hst : ((skidReg 0).outChan e).stalls 0 1 = 0 := by decide
  have hlt := hL e hadm 0 0 htr 1 (by omega)
  have hcnt : ((skidReg 0).outChan e).count (1 + 1) = 0 := by decide
  omega

/-! ### 3. Bounded-run checks via `#eval` -/

def checkBounded {σ : Type} (s : Stage σ Nat Nat) (e : Env Nat) (horizon : Nat) :
    List Nat × List Nat × Nat × Nat :=
  ( (s.inChan e).transfers horizon,
    (s.outChan e).transfers horizon,
    (s.inChan e).count horizon,
    (s.outChan e).count horizon )

def demoEnv : Env Nat where
  inValid  := fun t => t < 6
  inData   := fun t => 100 + t
  outReady := fun t => t != 2 && t != 3

#eval checkBounded (wireStage Nat) demoEnv 10
#eval checkBounded (simpleReg 0) demoEnv 12
#eval checkBounded (skidReg 0) demoEnv 10
#eval checkBounded (skidComb 0) demoEnv 10
#eval checkBounded (dropStage 0) demoEnv 10
#eval checkBounded (neverAcceptStage 0) demoEnv 10

end R001.Exp1
