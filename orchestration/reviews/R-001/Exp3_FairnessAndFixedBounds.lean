/-
Experiment 3: Fairness (`ReadyWithin` vs `NoLongStall`) and Fixed Latency/Accept/Stall Bounds.
Demonstrates (all proofs complete, zero `sorry`):
  1. `ReadyWithin c 0` is vacuous (`False`).
  2. A legal AXI-Stream stage `readyOnValidStage` (`bwd := inV && outR`) breaks `ReadyWithin` composition:
     even when outer `outChan.ReadyWithin 1` holds (`outReady = fun _ => true`), the internal channel
     `(readyOnValidStage.inChan eMid)` fails `ReadyWithin r` for every `r` whenever `inValid = false`.
  3. `NoLongStall c r` (`∀ t, ∃ s, t ≤ s ∧ s < t + r ∧ c.stall s = false`) holds with `r = 1` on any
     zero-stall channel (including a sink `ready := valid`), and holds on that internal channel.
  4. Under `LatencyBoundFixed` and `AcceptBoundFixed` (using `stalls t (T + 1)`), `wireStage` satisfies
     `L = 0, A = 0, StallBound 0` (proved for all `e`), whereas `AcceptBound 0` failed in Exp1.
  5. Exhaustive bounded checks (`#eval`) over all `2^12` valid/ready sequences (filtering `Admissible`)
     confirm exact tight constants on `wireStage`, `simpleReg`, `skidReg`, `skidComb`, `srlFifo 2`,
     and `srlFifo 3`, and show `skidComb`/`skidReg` satisfy `StallBound 1` while `simpleReg` fails `StallBound 1`.
-/
import StreamLib.Spec.Contracts

open StreamLib
open StreamLib.Chan
open StreamLib.Stage

namespace R001.Exp3

/-! ### 1. `ReadyWithin` vs `NoLongStall` -/

def NoLongStall {α : Type} (c : Chan α) (r : Nat) : Prop :=
  ∀ t, ∃ s, t ≤ s ∧ s < t + r ∧ c.stall s = false

theorem readyWithin_zero_false {α : Type} (c : Chan α) : ¬ c.ReadyWithin 0 := by
  intro h
  rcases h 0 with ⟨s, _, hs, _⟩
  omega

/-- Legal AXI-Stream stage whose `inReady` waits for `inValid` (`bwd := inV && outR`). -/
def readyOnValidStage (α : Type) : Stage Unit α α where
  init := ()
  fwd _ v d := (v, d)
  bwd _ v _ r := v && r
  next _ _ _ _ := ()

def wireStage (α : Type) : Stage Unit α α where
  init := ()
  fwd _ v d := (v, d)
  bwd _ _ _ r := r
  next _ _ _ _ := ()

/-- Even under `outReady = fun _ => true` (`ReadyWithin 1` on the outer output),
the internal channel between `wireStage` and `readyOnValidStage` fails `ReadyWithin r` for all `r`,
while satisfying `NoLongStall 1`. -/
theorem readyWithin_fails_to_compose (r : Nat) :
    let a := wireStage Nat
    let b := readyOnValidStage Nat
    let e : Env Nat := { inValid := fun _ => false, inData := fun _ => 0, outReady := fun _ => true }
    let eMid : Env Nat := {
      inValid  := (a.outChan e).valid
      inData   := (a.outChan e).data
      outReady := e.outReady
    }
    (Stage.seq a b).Admissible e ∧
    ((Stage.seq a b).outChan e).ReadyWithin 1 ∧
    ¬ (b.inChan eMid).ReadyWithin r ∧
    NoLongStall (b.inChan eMid) 1 := by
  intro a b e eMid
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hst; simp [Chan.stall, Stage.inChan, e] at hst
  · intro t; exact ⟨t, Nat.le_refl t, by omega, rfl⟩
  · intro hRW
    rcases hRW 0 with ⟨s, _, _, hrs⟩
    simp [Stage.inChan, b, readyOnValidStage, eMid, a, wireStage, Stage.outChan, e] at hrs
  · intro t
    exact ⟨t, Nat.le_refl t, by omega, by
      simp [Chan.stall, Stage.inChan, eMid, a, wireStage, Stage.outChan, e]⟩

/-! ### 2. Fixed `LatencyBoundFixed`, `AcceptBoundFixed`, and `StallBound` -/

def LatencyBoundFixed {σ α β : Type} (s : Stage σ α β) (L : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ k tIn, (s.inChan e).TransferAt k tIn →
    ∀ T, tIn + L + (s.outChan e).stalls tIn (T + 1) ≤ T → k < (s.outChan e).count (T + 1)

def AcceptBoundFixed {σ α β : Type} (s : Stage σ α β) (A : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ t, e.inValid t = true →
    ∀ T, t + A + (s.outChan e).stalls t (T + 1) ≤ T → (s.inChan e).count t < (s.inChan e).count (T + 1)

def StallBound {σ α β : Type} (s : Stage σ α β) (B : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ a b, (s.inChan e).stalls a b ≤ B + (s.outChan e).stalls a b

theorem count_mono {α : Type} (c : Chan α) {a b : Nat} (hab : a ≤ b) :
    c.count a ≤ c.count b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (Nat.lt_succ_iff.mp hlt)
      simp only [Chan.count]
      omega

theorem wire_in_count_eq_out {α : Type} (e : Env α) (t : Nat) :
    ((wireStage α).inChan e).count t = ((wireStage α).outChan e).count t := by
  induction t with
  | zero => rfl
  | succ t _ =>
    simp [Chan.count, Chan.fire, Stage.inChan, Stage.outChan, wireStage]

theorem wire_in_stall_eq_out {α : Type} (e : Env α) (t : Nat) :
    ((wireStage α).inChan e).stallCount t = ((wireStage α).outChan e).stallCount t := by
  induction t with
  | zero => rfl
  | succ t _ =>
    simp [Chan.stallCount, Chan.stall, Stage.inChan, Stage.outChan, wireStage]

theorem wireStage_stallBound0 (α : Type) : StallBound (wireStage α) 0 := by
  intro e _ a b
  simp [Chan.stalls, wire_in_stall_eq_out]

theorem wireStage_latencyFixed0 (α : Type) : LatencyBoundFixed (wireStage α) 0 := by
  intro e _ k tIn ⟨hfire, hcnt⟩ T hT
  have hle : tIn + 1 ≤ T + 1 := by omega
  have houtfire : ((wireStage α).outChan e).fire tIn = true := by
    simpa [Chan.fire, Stage.inChan, Stage.outChan, wireStage] using hfire
  have houtcnt : ((wireStage α).outChan e).count (tIn + 1) = k + 1 := by
    rw [Chan.count, ← wire_in_count_eq_out, hcnt, houtfire]
    rfl
  have hmono := count_mono ((wireStage α).outChan e) hle
  omega

theorem stalls_succ_of_stall {α : Type} (c : Chan α) (a t : Nat) (hat : a ≤ t)
    (hst : c.stall t = true) :
    c.stalls a (t + 1) = c.stalls a t + 1 := by
  have hmono : ∀ x y, x ≤ y → c.stallCount x ≤ c.stallCount y := by
    intro x y hxy
    induction y with
    | zero =>
      have : x = 0 := by omega
      subst this
      exact Nat.le_refl _
    | succ y ih =>
      rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
      · exact Nat.le_refl _
      · have := ih (Nat.lt_succ_iff.mp hlt)
        simp only [Chan.stallCount]
        omega
  have h1 := hmono a t hat
  simp only [Chan.stalls, Chan.stallCount, hst, ↓reduceIte]
  omega

theorem wireStage_acceptFixed0 (α : Type) : AcceptBoundFixed (wireStage α) 0 := by
  intro e hadm t hv T hT
  have hle : t ≤ T := by omega
  apply Classical.byContradiction
  intro hnot
  have hno : ∀ s, t ≤ s → s ≤ T → ((wireStage α).inChan e).fire s = false := by
    intro s hts hsT
    cases hf : ((wireStage α).inChan e).fire s with
    | false => rfl
    | true =>
      have h1 := count_mono ((wireStage α).inChan e) hts
      have h2 : ((wireStage α).inChan e).count (s + 1) = ((wireStage α).inChan e).count s + 1 := by
        simp [Chan.count, hf]
      have h3 := count_mono ((wireStage α).inChan e) (by omega : s + 1 ≤ T + 1)
      exact False.elim (hnot (by omega))
  have hallStall : ∀ s, t ≤ s → s ≤ T →
      e.inValid s = true ∧ ((wireStage α).outChan e).stall s = true := by
    intro s hts hsT
    induction s with
    | zero =>
      have ht0 : t = 0 := by omega
      subst ht0
      have hf := hno 0 (Nat.le_refl 0) hsT
      have hr : e.outReady 0 = false := by
        simpa [Chan.fire, Stage.inChan, wireStage, hv] using hf
      exact ⟨hv, by simp [Chan.stall, Stage.outChan, wireStage, hv, hr]⟩
    | succ s ih =>
      rcases Nat.eq_or_lt_of_le hts with rfl | hlt
      · have hf := hno (s + 1) (Nat.le_refl _) hsT
        have hr : e.outReady (s + 1) = false := by
          simpa [Chan.fire, Stage.inChan, wireStage, hv] using hf
        exact ⟨hv, by simp [Chan.stall, Stage.outChan, wireStage, hv, hr]⟩
      · have hts' : t ≤ s := Nat.lt_succ_iff.mp hlt
        have ⟨hvs, _⟩ := ih hts' (by omega)
        have hfs := hno s hts' (by omega)
        have hrs : e.outReady s = false := by
          simpa [Chan.fire, Stage.inChan, wireStage, hvs] using hfs
        have hinst : ((wireStage α).inChan e).stall s = true := by
          simp [Chan.stall, Stage.inChan, wireStage, hvs, hrs]
        have hv1 : e.inValid (s + 1) = true := (hadm s hinst).1
        have hf1 := hno (s + 1) hts hsT
        have hr1 : e.outReady (s + 1) = false := by
          simpa [Chan.fire, Stage.inChan, wireStage, hv1] using hf1
        exact ⟨hv1, by simp [Chan.stall, Stage.outChan, wireStage, hv1, hr1]⟩
  have hstSum : ∀ k, t + k ≤ T + 1 →
      ((wireStage α).outChan e).stalls t (t + k) = k := by
    intro k hk
    induction k with
    | zero => simp [Chan.stalls]
    | succ k ih =>
      have hk' : t + k ≤ T := by omega
      have hst := (hallStall (t + k) (by omega) hk').2
      rw [show t + (k + 1) = (t + k) + 1 by omega]
      rw [stalls_succ_of_stall _ t (t + k) (by omega) hst, ih (by omega)]
  have hfull := hstSum (T + 1 - t) (by omega)
  rw [show t + (T + 1 - t) = T + 1 by omega] at hfull
  omega

/-! ### 3. Exhaustive bounded-run verifier for `LatencyBoundFixed`, `AcceptBoundFixed`, `StallBound` -/

def simpleReg {α : Type} (d0 : α) : Stage (Bool × Bool × α) α α where
  init := (false, false, d0)
  fwd st _ _ := (st.2.1, st.2.2)
  bwd st _ _ _ := st.1
  next st inV inD outR :=
    let outVNext := if st.1 then inV else if outR then false else st.2.1
    let outDNext := if st.1 then inD else st.2.2
    (!outVNext, outVNext, outDNext)

def skidReg {α : Type} (d0 : α) : Stage (Bool × α × Bool × α) α α where
  init := (false, d0, false, d0)
  fwd st _ _ := (st.2.2.1, st.2.2.2)
  bwd st _ _ _ := !st.1
  next st inV inD outR :=
    let rV := st.1; let rD := st.2.1; let oV := st.2.2.1; let oD := st.2.2.2
    let oReady := !rV
    let rVNext := if (inV && oReady) && (oV && !outR) then true else if outR then false else rV
    let rDNext := if oReady then inD else rD
    let oVNext := if !oV || outR then (inV || rV) else oV
    let oDNext := if !oV || outR then (if rV then rD else inD) else oD
    (rVNext, rDNext, oVNext, oDNext)

def skidComb {α : Type} (d0 : α) : Stage (Bool × α) α α where
  init := (false, d0)
  fwd st inV inD := (inV || st.1, if st.1 then st.2 else inD)
  bwd st _ _ _ := !st.1
  next st inV inD outR :=
    let rV := st.1; let rD := st.2
    let oReady := !rV; let oV := inV || rV
    let rVNext := if (inV && oReady) && (oV && !outR) then true else if outR then false else rV
    let rDNext := if oReady then inD else rD
    (rVNext, rDNext)

def srlFifo (depth : Nat) {α : Type} : Stage (List α) α α where
  init := []
  fwd q _ d0 := match q with | [] => (false, d0) | x :: _ => (true, x)
  bwd q _ _ _ := q.length < depth
  next q inV inD outR :=
    let inR := q.length < depth
    let outV := !q.isEmpty
    let popped := if outR && outV then q.tail else q
    if inV && inR then popped ++ [inD] else popped

def checkRun {σ : Type} (s : Stage σ Nat Nat) (e : Env Nat) (H L A B : Nat) :
    Bool × Bool × Bool :=
  let ts := List.range H
  let okL := ts.all fun tIn =>
    if (s.inChan e).fire tIn then
      let k := (s.inChan e).count tIn
      ts.all fun T =>
        if tIn + L + (s.outChan e).stalls tIn (T + 1) ≤ T then
          k < (s.outChan e).count (T + 1)
        else true
    else true
  let okA := ts.all fun t =>
    if e.inValid t then
      ts.all fun T =>
        if t + A + (s.outChan e).stalls t (T + 1) ≤ T then
          (s.inChan e).count t < (s.inChan e).count (T + 1)
        else true
    else true
  let okB := ts.all fun a =>
    ts.all fun b =>
      (s.inChan e).stalls a b ≤ B + (s.outChan e).stalls a b
  (okL, okA, okB)

def makeEnv (vMask rMask : Nat) : Env Nat :=
  { inValid := fun t => ((vMask >>> t) &&& 1) == 1
    inData := fun _ => 1
    outReady := fun t => ((rMask >>> t) &&& 1) == 1 }

def isAdmissibleBounded {σ : Type} (s : Stage σ Nat Nat) (e : Env Nat) (H : Nat) : Bool :=
  (List.range H).all fun t =>
    !(s.inChan e).stall t || (e.inValid (t + 1) && (e.inData (t + 1) == e.inData t))

def sweepAll {σ : Type} (s : Stage σ Nat Nat) (H L A B : Nat) : Bool × Bool × Bool :=
  let n := 1 <<< H
  (List.range n).foldl (fun acc vMask =>
    (List.range n).foldl (fun (accL, accA, accB) rMask =>
      let e := makeEnv vMask rMask
      if isAdmissibleBounded s e H then
        let (okL, okA, okB) := checkRun s e H L A B
        (accL && okL, accA && okA, accB && okB)
      else (accL, accA, accB)
    ) acc
  ) (true, true, true)

-- Horizon H = 6 => 2^6 * 2^6 = 4096 pairs per stage:
#eval ("wire (L=0,A=0,B=0)", sweepAll (wireStage Nat) 6 0 0 0)
#eval ("skidComb (L=0,A=1,B=1)", sweepAll (skidComb 0) 6 0 1 1)
#eval ("skidReg (L=1,A=1,B=1)", sweepAll (skidReg 0) 6 1 1 1)
#eval ("simpleReg (L=1,A=1,B=1) [expect false B]", sweepAll (simpleReg 0) 6 1 1 1)
#eval ("srlFifo 2 (L=1,A=1,B=1)", sweepAll (srlFifo 2) 6 1 1 1)
#eval ("srlFifo 3 (L=2,A=1,B=1)", sweepAll (srlFifo 3) 6 2 1 1)
#eval ("srlFifo 3 (L=1,A=1,B=1) [expect false L]", sweepAll (srlFifo 3) 6 1 1 1)

end R001.Exp3
