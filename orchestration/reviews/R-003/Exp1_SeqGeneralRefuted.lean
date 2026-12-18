/-
R-003 Experiment 1: `SeqLatencyGeneralStatement` (spec v2, `Contracts.lean`) is false. Independent check of R-002's
finding. Scratch, not part of the library. Run: `lake env lean orchestration/reviews/R-003/Exp1_SeqGeneralRefuted.lean`.

`a` is R-002's `spoofer`: its output is always valid (it emits beats it never received), and it accepts input only
on the second ready cycle of an offer. `b` is not R-002's `simpleReg` but a simpler bubble-inserting stage,
`bubbler` (a wire that is not ready in the cycle after each transfer), chosen so that every hypothesis has a short
proof for all environments. Every hypothesis of the statement is proved for all environments, and the composite
violates the claimed `AcceptBound`. Expected axioms: `propext`, `Classical.choice`, `Quot.sound` at most.

Root cause: the bound `(Ca + 1) * Ab` counts one stall burst on the middle channel per item inside `a`, but a stage
that emits beats it never received (out-count above in-count) creates extra bursts that `Capacity` does not see.
-/
import StreamLib.Spec.Contracts

open StreamLib

namespace R003.Exp1

/-! ### Generic channel lemmas -/

theorem count_mono {α : Type} (c : Chan α) {a b : Nat} (h : a ≤ b) : c.count a ≤ c.count b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (Nat.lt_succ_iff.mp hlt)
      simp only [Chan.count]
      omega

theorem stallCount_mono {α : Type} (c : Chan α) {a b : Nat} (h : a ≤ b) : c.stallCount a ≤ c.stallCount b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (Nat.lt_succ_iff.mp hlt)
      simp only [Chan.stallCount]
      omega

theorem stalls_succ {α : Type} (c : Chan α) {t u : Nat} (h : t ≤ u) :
    c.stalls t (u + 1) = c.stalls t u + (if c.stall u then 1 else 0) := by
  have := stallCount_mono c h
  simp only [Chan.stalls, Chan.stallCount]
  omega

theorem fire_imp_count_le {α β : Type} (c : Chan α) (c' : Chan β)
    (h : ∀ t, c.fire t = true → c'.fire t = true) : ∀ t, c.count t ≤ c'.count t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have ih := fire_imp_count_le c c' h t
    simp only [Chan.count]
    cases hf : c.fire t
    · simp only [Bool.false_eq_true, ite_false]
      split <;> omega
    · simp only [ite_true, h t hf]
      omega

/-! ### Two sufficient criteria -/

variable {σ α β : Type}

/-- If every input transfer is matched by an output transfer in the same cycle, the stage has latency 0 and
capacity 0 (in the spec's index-counting sense). -/
theorem latency0_of_fire {s : Stage σ α β}
    (h : ∀ e t, (s.inChan e).fire t = true → (s.outChan e).fire t = true) : s.LatencyBound 0 := by
  intro e _ k tIn ⟨hf, hk⟩ T hT
  have hle := fire_imp_count_le (s.inChan e) (s.outChan e) (h e) tIn
  have hout : (s.outChan e).count (tIn + 1) = (s.outChan e).count tIn + 1 := by
    simp [Chan.count, h e tIn hf]
  have hmono := count_mono (s.outChan e) (show tIn + 1 ≤ T + 1 by omega)
  omega

theorem capacity0_of_fire {s : Stage σ α β}
    (h : ∀ e t, (s.inChan e).fire t = true → (s.outChan e).fire t = true) : s.Capacity 0 := by
  intro e _ t
  have := fire_imp_count_le (s.inChan e) (s.outChan e) (h e) t
  omega

/-- Acceptance criterion: if, while an offer made at cycle `t` waits through `[t, t + n)`, at most `A` of those
cycles are not output stalls, then `AcceptBound A` holds. -/
theorem accept_of_window {s : Stage σ α β} (A : Nat)
    (h : ∀ e, s.Admissible e → ∀ t, e.inValid t = true → ∀ n,
      (∀ u, t ≤ u → u < t + n → (s.inChan e).fire u = false) → n ≤ A + (s.outChan e).stalls t (t + n)) :
    s.AcceptBound A := by
  intro e he t hv T hT
  apply Classical.byContradiction
  intro hnot
  have hno : ∀ u, t ≤ u → u < t + (T + 1 - t) → (s.inChan e).fire u = false := by
    intro u htu hu
    cases hf : (s.inChan e).fire u with
    | false => rfl
    | true =>
      exfalso
      apply hnot
      have h1 := count_mono (s.inChan e) htu
      have h2 := count_mono (s.inChan e) (show u + 1 ≤ T + 1 by omega)
      have h3 : (s.inChan e).count (u + 1) = (s.inChan e).count u + 1 := by simp [Chan.count, hf]
      omega
  have := h e he t hv (T + 1 - t) hno
  rw [show t + (T + 1 - t) = T + 1 by omega] at this
  omega

/-! ### `a`: R-002's spoofer -/

/-- State: "the current offer has already let one ready cycle pass". Output always valid. -/
def spoofer : Stage Bool Unit Unit where
  init := false
  fwd _ _ _ := (true, ())
  bwd sk v _ r := v && sk && r
  next sk v _ r := v && ((!sk && r) || (sk && !r))

theorem spoofer_inFire (e : Env Unit) (u : Nat) :
    (spoofer.inChan e).fire u = (e.inValid u && (spoofer.state e u && e.outReady u)) := by
  show (e.inValid u && (e.inValid u && spoofer.state e u && e.outReady u)) = _
  cases e.inValid u <;> cases spoofer.state e u <;> cases e.outReady u <;> rfl

theorem spoofer_inStall (e : Env Unit) (u : Nat) :
    (spoofer.inChan e).stall u = (e.inValid u && !(spoofer.state e u && e.outReady u)) := by
  show (e.inValid u && !(e.inValid u && spoofer.state e u && e.outReady u)) = _
  cases e.inValid u <;> cases spoofer.state e u <;> cases e.outReady u <;> rfl

theorem spoofer_outFire (e : Env Unit) (u : Nat) : (spoofer.outChan e).fire u = e.outReady u := by
  show (true && e.outReady u) = _
  cases e.outReady u <;> rfl

theorem spoofer_outStall (e : Env Unit) (u : Nat) : (spoofer.outChan e).stall u = !e.outReady u := by
  show (true && !e.outReady u) = _
  cases e.outReady u <;> rfl

theorem spoofer_next (e : Env Unit) (u : Nat) :
    spoofer.state e (u + 1) = (e.inValid u &&
      ((!spoofer.state e u && e.outReady u) || (spoofer.state e u && !e.outReady u))) := rfl

theorem spoofer_fire (e : Env Unit) (t : Nat) :
    (spoofer.inChan e).fire t = true → (spoofer.outChan e).fire t = true := by
  rw [spoofer_inFire, spoofer_outFire]
  cases e.inValid t <;> cases spoofer.state e t <;> cases e.outReady t <;> decide

theorem spoofer_latency0 : spoofer.LatencyBound 0 := latency0_of_fire spoofer_fire

theorem spoofer_capacity0 : spoofer.Capacity 0 := capacity0_of_fire spoofer_fire

theorem spoofer_outStable : spoofer.OutStable := by
  intro e _ t _
  exact ⟨rfl, rfl⟩

theorem spoofer_accept1 : spoofer.AcceptBound 1 := by
  apply accept_of_window
  intro e he t hv n hwin
  -- invariant over the waiting window [t, t + n)
  have key : ∀ n, (∀ u, t ≤ u → u < t + n → (spoofer.inChan e).fire u = false) →
      e.inValid (t + n) = true ∧ n ≤ 1 + (spoofer.outChan e).stalls t (t + n) ∧
      (n = 1 + (spoofer.outChan e).stalls t (t + n) → spoofer.state e (t + n) = true) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨hv, by simp, by simp [Chan.stalls]⟩
    | succ n ih =>
      intro hno
      obtain ⟨hvn, hle, hst⟩ := ih (fun u h1 h2 => hno u h1 (by omega))
      have hf := hno (t + n) (by omega) (by omega)
      have hS := stalls_succ (spoofer.outChan e) (show t ≤ t + n by omega)
      have hinStall : (spoofer.inChan e).stall (t + n) = true := by
        rw [spoofer_inStall, hvn]
        rw [spoofer_inFire, hvn] at hf
        revert hf
        cases spoofer.state e (t + n) <;> cases e.outReady (t + n) <;> decide
      have hv1 : e.inValid (t + n + 1) = true := (he (t + n) hinStall).1
      rw [show t + (n + 1) = t + n + 1 by omega]
      refine ⟨hv1, ?_⟩
      rw [hS, spoofer_outStall, spoofer_next, hvn]
      rw [spoofer_inFire, hvn] at hf
      revert hf hst
      cases e.outReady (t + n) <;> cases spoofer.state e (t + n) <;> simp <;> omega
  exact (key n hwin).2.1

/-! ### `b`: a stage with one bubble after each transfer -/

/-- State: "busy" (a transfer happened in the previous cycle). Passes data straight through when not busy. -/
def bubbler : Stage Bool Unit Unit where
  init := false
  fwd busy v d := (v && !busy, d)
  bwd busy _ _ r := !busy && r
  next busy v _ r := v && !busy && r

theorem bubbler_inFire (e : Env Unit) (u : Nat) :
    (bubbler.inChan e).fire u = (e.inValid u && (!bubbler.state e u && e.outReady u)) := rfl

theorem bubbler_inStall (e : Env Unit) (u : Nat) :
    (bubbler.inChan e).stall u = (e.inValid u && !(!bubbler.state e u && e.outReady u)) := rfl

theorem bubbler_outFire (e : Env Unit) (u : Nat) :
    (bubbler.outChan e).fire u = (e.inValid u && !bubbler.state e u && e.outReady u) := rfl

theorem bubbler_outStall (e : Env Unit) (u : Nat) :
    (bubbler.outChan e).stall u = (e.inValid u && !bubbler.state e u && !e.outReady u) := rfl

theorem bubbler_next (e : Env Unit) (u : Nat) :
    bubbler.state e (u + 1) = (e.inValid u && !bubbler.state e u && e.outReady u) := rfl

theorem bubbler_fire (e : Env Unit) (t : Nat) :
    (bubbler.inChan e).fire t = true → (bubbler.outChan e).fire t = true := by
  rw [bubbler_inFire, bubbler_outFire]
  cases e.inValid t <;> cases bubbler.state e t <;> cases e.outReady t <;> decide

theorem bubbler_latency0 : bubbler.LatencyBound 0 := latency0_of_fire bubbler_fire

theorem bubbler_accept1 : bubbler.AcceptBound 1 := by
  apply accept_of_window
  intro e he t hv n hwin
  have key : ∀ n, (∀ u, t ≤ u → u < t + n → (bubbler.inChan e).fire u = false) →
      e.inValid (t + n) = true ∧ n ≤ 1 + (bubbler.outChan e).stalls t (t + n) ∧
      (1 ≤ n → bubbler.state e (t + n) = false) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨hv, by simp, fun h => absurd h (by omega)⟩
    | succ n ih =>
      intro hno
      obtain ⟨hvn, hle, hbusy⟩ := ih (fun u h1 h2 => hno u h1 (by omega))
      have hf := hno (t + n) (by omega) (by omega)
      have hS := stalls_succ (bubbler.outChan e) (show t ≤ t + n by omega)
      have hinStall : (bubbler.inChan e).stall (t + n) = true := by
        rw [bubbler_inStall, hvn]
        rw [bubbler_inFire, hvn] at hf
        revert hf
        cases bubbler.state e (t + n) <;> cases e.outReady (t + n) <;> decide
      have hv1 : e.inValid (t + n + 1) = true := (he (t + n) hinStall).1
      rw [show t + (n + 1) = t + n + 1 by omega]
      refine ⟨hv1, ?_⟩
      rw [hS, bubbler_outStall, bubbler_next, hvn]
      rw [bubbler_inFire, hvn] at hf
      revert hf hbusy
      cases e.outReady (t + n) <;> cases bubbler.state e (t + n) <;> simp <;> omega
  exact (key n hwin).2.1

/-! ### The counterexample -/

/-- Upstream offers from cycle 1 on; downstream is always ready. -/
def ce : Env Unit := { inValid := fun t => decide (1 ≤ t), inData := fun _ => (), outReady := fun _ => true }

theorem ce_admissible : (spoofer.seq bubbler).Admissible ce := by
  intro t _
  exact ⟨by simp [Stage.inChan, ce], rfl⟩

/-- The offer made at cycle 1 is still waiting at cycle 3, with no output stall at all. -/
theorem ce_violates : ¬ (spoofer.seq bubbler).AcceptBound 2 := by
  intro h
  have := h ce ce_admissible 1 (by decide) 3 (by decide)
  revert this
  decide

/-- The spec-v2 statement, kept here verbatim: spec v3 (ADR-002) replaced it by adding `a.NoSpurious`. -/
def SeqLatencyGeneralStatementV2 : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ) (Ca La Aa Lb Ab : Nat),
    a.Capacity Ca → a.OutStable → a.LatencyBound La → a.AcceptBound Aa →
    b.LatencyBound Lb → b.AcceptBound Ab →
    (a.seq b).LatencyBound (La + Lb + Ca * Ab) ∧ (a.seq b).AcceptBound (Aa + (Ca + 1) * Ab)

theorem not_seqLatencyGeneral : ¬ SeqLatencyGeneralStatementV2 := by
  intro h
  have := (h Bool Bool Unit Unit Unit spoofer bubbler 0 0 1 0 1 spoofer_capacity0 spoofer_outStable
    spoofer_latency0 spoofer_accept1 bubbler_latency0 bubbler_accept1).2
  exact ce_violates this

#print axioms not_seqLatencyGeneral

/-! ### The trace, for the record -/

#eval (List.range 6).map fun t =>
  let s := spoofer.seq bubbler
  (t, (s.inChan ce).valid t, (s.inChan ce).fire t, (s.outChan ce).fire t, (s.outChan ce).stall t)

end R003.Exp1
