/-
Experiment 2: Counterexamples to `LatencyBound (a ⨾ b) (La + Lb)` and `LatencyBound (a ⨾ b) (La + Lb + Cb)`.
Models:
  - `srlFifo depth`: synchronous FIFO matching `axis_srl_fifo.v`
  - `simpleReg`: 1-entry simple register (`axis_register.v` REG_TYPE=1)
  - `skidReg`: 2-entry skid buffer (`skidbuffer.v` OPT_OUTREG=1)
Shows via kernel-checked counterexample theorems (and `#eval` trace inspection):
  1. `(srlFifo 4 0) ⨾ (simpleReg 0)` violates `LatencyBound _ (La + Lb)` AND `LatencyBound _ (La + Lb + Cb)`
     even using the generous single-stage parameters `La = 4, Lb = 2, Cb = 1` (`4 + 2 + 1 = 7`, actual unstalled latency = `8`).
  2. `(simpleReg 0 ⨾ simpleReg 0) ⨾ simpleReg 0` has unstalled latency `4 > 3 = 1 + 1 + 1`,
     and 4 simple registers in series have unstalled latency `6 > 4`.
  3. Under the off-by-one-fixed `LatencyBound'` (counting stalls in `[tIn, T]`),
     even `(srlFifo 2 0) ⨾ (skidReg 0)` (with bubble-free `skidReg`) violates `La + Lb = 1 + 1 = 2`
     (actual unstalled latency = `3`), while `(srlFifo 2 0) ⨾ (simpleReg 0)` violates `La + Lb + Cb = 1 + 1 + 1 = 3`
     (actual unstalled latency = `4`).
-/
import StreamLib.Spec.Contracts

open StreamLib
open StreamLib.Chan
open StreamLib.Stage

namespace R001.Exp2

/-- Synchronous FIFO of capacity `depth` matching `axis_srl_fifo.v`
(full when `q.length == depth`, empty when `q.isEmpty`, simultaneous push/pop allowed when `0 < q.length < depth`). -/
def srlFifo (depth : Nat) {α : Type} : Stage (List α) α α where
  init := []
  fwd q _ d0 := match q with
    | [] => (false, d0)
    | x :: _ => (true, x)
  bwd q _ _ _ := q.length < depth
  next q inV inD outR :=
    let inR := q.length < depth
    let outV := !q.isEmpty
    let popped := if outR && outV then q.tail else q
    if inV && inR then popped ++ [inD] else popped

/-- Simple 1-entry register (`axis_register.v` REG_TYPE=1, post-reset). -/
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

/-- Registered-output skid buffer (`skidbuffer.v` OPT_OUTREG=1). -/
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

/-- Proposed fixed `LatencyBound'` (counting output stalls in `[tIn, T]`, matching `count (T + 1)`). -/
def LatencyBoundFixed {σ α : Type} (s : Stage σ α α) (L : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ k tIn, (s.inChan e).TransferAt k tIn →
    ∀ T, tIn + L + (s.outChan e).stalls tIn (T + 1) ≤ T → k < (s.outChan e).count (T + 1)

theorem constData_admissible {σ α β : Type} (s : Stage σ α β)
    (v : Nat → Bool) (d : α) (r : Nat → Bool) (hv : ∀ t, v t = true) :
    s.Admissible { inValid := v, inData := fun _ => d, outReady := r } := by
  intro t _
  simp [Stage.inChan, hv]

/-! ### 1. Counterexample to BOTH `La + Lb` and `La + Lb + Cb` on current `LatencyBound` -/

/-- `a = srlFifo 4` (`La = 4, Ca = 4`), `b = simpleReg` (`Lb = 2, Cb = 1, Ab = 1`).
Here `La + Lb = 6` and `La + Lb + Cb = 7`, yet item `k = 4` enters at `tIn = 4`
with `outReady = true` for all `t ≥ 4` (zero output stalls in `[4, 12]`) and
does not exit until `tOut = 12` (`12 - 4 = 8 > 7`). -/
def fifo4PlusSimple : Stage (List Nat × (Bool × Bool × Nat)) Nat Nat :=
  Stage.seq (srlFifo 4) (simpleReg 0)

def envFifo4 : Env Nat where
  inValid  := fun _ => true
  inData   := fun t => t
  outReady := fun t => !(t < 4)

-- Note: inValid is always true, wait: inData changes per cycle!
-- Let's check Admissible: whenever `inChan.stall t`, `inData (t+1)` must equal `inData t`!
-- Even simpler: keep `inData := fun _ => 1` so Admissible holds trivially!
def envFifo4Const : Env Nat where
  inValid  := fun _ => true
  inData   := fun _ => 1
  outReady := fun t => !(t < 4)

def trace {σ : Type} (s : Stage σ Nat Nat) (e : Env Nat) (n : Nat) :
    List (Nat × Bool × Bool × Bool × Bool × Nat × Nat) :=
  (List.range n).map fun t =>
    (t, (s.inChan e).valid t, (s.inChan e).ready t,
        (s.outChan e).valid t, (s.outChan e).ready t,
        (s.inChan e).count t, (s.outChan e).count t)

-- Inspect trace of `fifo4PlusSimple` under `envFifo4Const` for cycles 0..14:
-- At t = 4: k = 4 enters (`in.fire 4`, `in.count 4 = 4`), `outReady = true` for t ≥ 4.
-- At t = 12: `out.count 12 = 4`, `out.count 13 = 5` (item 4 exits at t = 12, latency = 8).
#eval trace fifo4PlusSimple envFifo4Const 14

theorem fifo4PlusSimple_breaks_La_plus_Lb_plus_Cb :
    ¬ fifo4PlusSimple.LatencyBound (4 + 2 + 1) := by
  intro hL
  have hadm : fifo4PlusSimple.Admissible envFifo4Const :=
    constData_admissible _ _ _ _ (fun _ => rfl)
  have htr : (fifo4PlusSimple.inChan envFifo4Const).TransferAt 4 4 := by
    constructor <;> decide
  have hst : (fifo4PlusSimple.outChan envFifo4Const).stalls 4 11 = 0 := by decide
  have hlt := hL envFifo4Const hadm 4 4 htr 11 (by omega)
  have hcnt : (fifo4PlusSimple.outChan envFifo4Const).count (11 + 1) = 4 := by decide
  omega

theorem fifo4PlusSimple_breaks_La_plus_Lb :
    ¬ fifo4PlusSimple.LatencyBound (4 + 2) := by
  intro hL
  have hadm : fifo4PlusSimple.Admissible envFifo4Const :=
    constData_admissible _ _ _ _ (fun _ => rfl)
  have htr : (fifo4PlusSimple.inChan envFifo4Const).TransferAt 4 4 := by
    constructor <;> decide
  have hst : (fifo4PlusSimple.outChan envFifo4Const).stalls 4 10 = 0 := by decide
  have hlt := hL envFifo4Const hadm 4 4 htr 10 (by omega)
  have hcnt : (fifo4PlusSimple.outChan envFifo4Const).count (10 + 1) = 4 := by decide
  omega

/-! ### 2. Counterexamples under `LatencyBoundFixed` (the off-by-one-fixed bound) -/

-- 2a. `srlFifo 2` (`La = 1`) ⨾ `simpleReg` (`Lb = 1, Cb = 1`) has unstalled latency `4 > 3 = La + Lb + Cb`
def fifo2PlusSimple : Stage (List Nat × (Bool × Bool × Nat)) Nat Nat :=
  Stage.seq (srlFifo 2) (simpleReg 0)

def envFifo2 : Env Nat where
  inValid  := fun _ => true
  inData   := fun _ => 1
  outReady := fun t => !(t < 2)

#eval trace fifo2PlusSimple envFifo2 9

theorem fifo2PlusSimple_breaks_fixed_La_plus_Lb_plus_Cb :
    ¬ LatencyBoundFixed fifo2PlusSimple (1 + 1 + 1) := by
  intro hL
  have hadm : fifo2PlusSimple.Admissible envFifo2 :=
    constData_admissible _ _ _ _ (fun _ => rfl)
  have htr : (fifo2PlusSimple.inChan envFifo2).TransferAt 2 2 := by
    constructor <;> decide
  have hst : (fifo2PlusSimple.outChan envFifo2).stalls 2 (5 + 1) = 0 := by decide
  have hlt := hL envFifo2 hadm 2 2 htr 5 (by omega)
  have hcnt : (fifo2PlusSimple.outChan envFifo2).count (5 + 1) = 2 := by decide
  omega

-- 2b. Even with bubble-free `skidReg` (`Lb = 1`), `srlFifo 2` (`La = 1`) ⨾ `skidReg` breaks `La + Lb = 2`
def fifo2PlusSkid : Stage (List Nat × (Bool × Nat × Bool × Nat)) Nat Nat :=
  Stage.seq (srlFifo 2) (skidReg 0)

def envFifo2Skid : Env Nat where
  inValid  := fun _ => true
  inData   := fun _ => 1
  outReady := fun t => !(t < 3)

#eval trace fifo2PlusSkid envFifo2Skid 9

theorem fifo2PlusSkid_breaks_fixed_La_plus_Lb :
    ¬ LatencyBoundFixed fifo2PlusSkid (1 + 1) := by
  intro hL
  have hadm : fifo2PlusSkid.Admissible envFifo2Skid :=
    constData_admissible _ _ _ _ (fun _ => rfl)
  have htr : (fifo2PlusSkid.inChan envFifo2Skid).TransferAt 3 3 := by
    constructor <;> decide
  have hst : (fifo2PlusSkid.outChan envFifo2Skid).stalls 3 (5 + 1) = 0 := by decide
  have hlt := hL envFifo2Skid hadm 3 3 htr 5 (by omega)
  have hcnt : (fifo2PlusSkid.outChan envFifo2Skid).count (5 + 1) = 3 := by decide
  omega

/-! ### 3. Multi-stage pipeline scaling: `simpleReg` chain vs `skidReg` chain -/

def pipeSimple3 := Stage.seq (Stage.seq (simpleReg 0) (simpleReg 0)) (simpleReg 0)
def pipeSimple4 := Stage.seq pipeSimple3 (simpleReg 0)
def pipeSkid3   := Stage.seq (Stage.seq (skidReg 0) (skidReg 0)) (skidReg 0)
def pipeSkid4   := Stage.seq pipeSkid3 (skidReg 0)

def envPipeBackpressure : Env Nat where
  inValid  := fun _ => true
  inData   := fun _ => 1
  outReady := fun t => !(t < 6)

-- Check unstalled latency of item entering at t = 6 (first unstalled cycle):
#eval trace pipeSimple3 envPipeBackpressure 14
#eval trace pipeSimple4 envPipeBackpressure 16
#eval trace pipeSkid3 envPipeBackpressure 12
#eval trace pipeSkid4 envPipeBackpressure 13

-- Verify 3 simple registers break `1 + 1 + 1 = 3` (takes 4 cycles after t = 4):
def envPipe3 : Env Nat where
  inValid  := fun _ => true
  inData   := fun _ => 1
  outReady := fun t => !(t < 5)

#eval trace pipeSimple3 envPipe3 12

theorem pipeSimple3_breaks_fixed_sum :
    ¬ LatencyBoundFixed pipeSimple3 3 := by
  intro hL
  have hadm : pipeSimple3.Admissible envPipe3 :=
    constData_admissible _ _ _ _ (fun _ => rfl)
  have htr : (pipeSimple3.inChan envPipe3).TransferAt 2 5 := by
    constructor <;> decide
  have hst : (pipeSimple3.outChan envPipe3).stalls 5 (8 + 1) = 0 := by decide
  have hlt := hL envPipe3 hadm 2 5 htr 8 (by omega)
  have hcnt : (pipeSimple3.outChan envPipe3).count (8 + 1) = 2 := by decide
  omega

end R001.Exp2
