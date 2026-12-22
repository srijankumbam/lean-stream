import StreamLib.Proofs.Chan
import StreamLib.Spec.Contracts

namespace StreamLib

namespace Stage

variable {σ τ α β γ : Type}

/-- The environment seen by the first stage in `a.seq b`. -/
def midEnv (a : Stage σ α β) (b : Stage τ β γ) (e : Env α) : Env α where
  inValid := e.inValid
  inData := e.inData
  outReady := fun t =>
    let st := (a.seq b).state e t
    let m := a.fwd st.1 (e.inValid t) (e.inData t)
    b.bwd st.2 m.1 m.2 (e.outReady t)

/-- The environment seen by the second stage in `a.seq b`. -/
def bEnv (a : Stage σ α β) (b : Stage τ β γ) (e : Env α) : Env β where
  inValid := fun t => (a.fwd ((a.seq b).state e t).1 (e.inValid t) (e.inData t)).1
  inData := fun t => (a.fwd ((a.seq b).state e t).1 (e.inValid t) (e.inData t)).2
  outReady := e.outReady

theorem seq_state (a : Stage σ α β) (b : Stage τ β γ) (e : Env α) (t : Nat) :
    (a.seq b).state e t = (a.state (a.midEnv b e) t, b.state (a.bEnv b e) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ha : ((a.seq b).state e t).1 = a.state (a.midEnv b e) t := congrArg Prod.fst ih
    have hb : ((a.seq b).state e t).2 = b.state (a.bEnv b e) t := congrArg Prod.snd ih
    change (a.next ((a.seq b).state e t).1 (e.inValid t) (e.inData t) ((a.midEnv b e).outReady t),
      b.next ((a.seq b).state e t).2 ((a.bEnv b e).inValid t) ((a.bEnv b e).inData t) (e.outReady t)) =
      (a.next (a.state (a.midEnv b e) t) (e.inValid t) (e.inData t) ((a.midEnv b e).outReady t),
      b.next (b.state (a.bEnv b e) t) ((a.bEnv b e).inValid t) ((a.bEnv b e).inData t) (e.outReady t))
    rw [ha, hb]

theorem seq_inChan (a : Stage σ α β) (b : Stage τ β γ) (e : Env α) :
    (a.seq b).inChan e = a.inChan (a.midEnv b e) := by
  unfold inChan
  congr 1
  funext t
  change a.bwd ((a.seq b).state e t).1 (e.inValid t) (e.inData t) ((a.midEnv b e).outReady t) =
    a.bwd (a.state (a.midEnv b e) t) (e.inValid t) (e.inData t) ((a.midEnv b e).outReady t)
  rw [show ((a.seq b).state e t).1 = a.state (a.midEnv b e) t from congrArg Prod.fst (a.seq_state b e t)]

theorem seq_outChan (a : Stage σ α β) (b : Stage τ β γ) (e : Env α) :
    (a.seq b).outChan e = b.outChan (a.bEnv b e) := by
  have hf (t : Nat) : (a.seq b).fwd ((a.seq b).state e t) (e.inValid t) (e.inData t) =
      b.fwd (b.state (a.bEnv b e) t) ((a.bEnv b e).inValid t) ((a.bEnv b e).inData t) := by
    change b.fwd ((a.seq b).state e t).2 ((a.bEnv b e).inValid t) ((a.bEnv b e).inData t) = _
    rw [show ((a.seq b).state e t).2 = b.state (a.bEnv b e) t from congrArg Prod.snd (a.seq_state b e t)]
  simp only [outChan, hf]
  rfl

theorem seq_mid (a : Stage σ α β) (b : Stage τ β γ) (e : Env α) :
    a.outChan (a.midEnv b e) = b.inChan (a.bEnv b e) := by
  have hf (t : Nat) : a.fwd (a.state (a.midEnv b e) t) (e.inValid t) (e.inData t) =
      ((a.bEnv b e).inValid t, (a.bEnv b e).inData t) := by
    change a.fwd (a.state (a.midEnv b e) t) (e.inValid t) (e.inData t) =
      a.fwd ((a.seq b).state e t).1 (e.inValid t) (e.inData t)
    rw [show ((a.seq b).state e t).1 = a.state (a.midEnv b e) t from congrArg Prod.fst (a.seq_state b e t)]
  have hr (t : Nat) : (a.midEnv b e).outReady t = (b.inChan (a.bEnv b e)).ready t := by
    change b.bwd ((a.seq b).state e t).2 ((a.bEnv b e).inValid t) ((a.bEnv b e).inData t) (e.outReady t) =
      b.bwd (b.state (a.bEnv b e) t) ((a.bEnv b e).inValid t) ((a.bEnv b e).inData t) (e.outReady t)
    rw [show ((a.seq b).state e t).2 = b.state (a.bEnv b e) t from congrArg Prod.snd (a.seq_state b e t)]
  unfold outChan inChan
  congr 1
  · funext t
    exact congrArg Prod.fst (hf t)
  · exact funext hr
  · funext t
    exact congrArg Prod.snd (hf t)

/-- Admissibility of the outer environment gives admissibility for the first stage. -/
theorem seq_midEnv_admissible (a : Stage σ α β) (b : Stage τ β γ) (e : Env α)
    (he : (a.seq b).Admissible e) : a.Admissible (a.midEnv b e) := by
  simpa only [Admissible, seq_inChan] using he

/-- Output stability of the first stage makes the second stage's source admissible. -/
theorem seq_mid_admissible (a : Stage σ α β) (b : Stage τ β γ) (e : Env α)
    (ha : a.OutStable) (he : (a.seq b).Admissible e) : b.Admissible (a.bEnv b e) := by
  simpa only [Admissible, seq_mid] using ha (a.midEnv b e) (a.seq_midEnv_admissible b e he)

/-- Two stages with the same input and output channel traces in every environment. -/
def ObsEquiv (s : Stage σ α β) (s' : Stage τ α β) : Prop :=
  ∀ e, s.inChan e = s'.inChan e ∧ s.outChan e = s'.outChan e

theorem streamContract_of_obsEquiv {s : Stage σ α β} {s' : Stage τ α β}
    {F : List α → List β} {C L A B : Nat} (h : s.ObsEquiv s')
    (hc : StreamContract s F C L A B) : StreamContract s' F C L A B := by
  have hin (e : Env α) := (h e).1
  have hout (e : Env α) := (h e).2
  constructor
  · simpa only [Refines, Admissible, hin, hout] using hc.refines
  · simpa only [Capacity, Admissible, hin, hout] using hc.capacity
  · simpa only [OutStable, Admissible, hin, hout] using hc.outStable
  · simpa only [LatencyBound, Admissible, hin, hout] using hc.latency
  · simpa only [AcceptBound, Admissible, hin, hout] using hc.accept
  · simpa only [StallBound, Admissible, hin, hout] using hc.stall
  · simpa only [NonVacuous, Admissible, hin, hout] using hc.nonVacuous

end Stage

theorem seqRefines : SeqRefinesStatement := by
  intro σ τ α β γ a b F G ha hb hs hG e he t
  have h₁ := ha (a.midEnv b e) (a.seq_midEnv_admissible b e he) t
  have h₂ := hb (a.bEnv b e) (a.seq_mid_admissible b e hs he) t
  rw [← a.seq_mid b e] at h₂
  rw [a.seq_inChan b e, a.seq_outChan b e]
  exact h₂.trans (hG _ _ h₁)

theorem seqOutStable : SeqOutStableStatement := by
  intro σ τ α β γ a b ha hb e he
  rw [a.seq_outChan b e]
  exact hb (a.bEnv b e) (a.seq_mid_admissible b e ha he)

theorem seqCapacity : SeqCapacityStatement := by
  intro σ τ α β γ a b Ca Cb hs ha hb e he t
  have h₁ := ha (a.midEnv b e) (a.seq_midEnv_admissible b e he) t
  have h₂ := hb (a.bEnv b e) (a.seq_mid_admissible b e hs he) t
  rw [← a.seq_mid b e] at h₂
  rw [a.seq_inChan b e, a.seq_outChan b e]
  omega

theorem refinesNoSpurious : RefinesNoSpuriousStatement := by
  intro σ α β s F hF hR e he t
  have hp := (hR e he t).length_le
  rw [Chan.transfers_length] at hp
  have hl := hF ((s.inChan e).transfers t)
  rw [Chan.transfers_length] at hl
  omega

theorem nonVacuousOfBounds : NonVacuousOfBoundsStatement := by
  intro σ α β s L A hα hL hA
  obtain ⟨d⟩ := hα
  let e : Env α := ⟨fun _ => true, fun _ => d, fun _ => true⟩
  have he : s.Admissible e := by
    intro t _
    exact ⟨rfl, rfl⟩
  have hstall (t : Nat) : (s.outChan e).stall t = false := by
    simp [chan_simps, Stage.outChan, e]
  have hn (t : Nat) : (s.outChan e).stallCount t = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [Chan.stallCount, ih, hstall]
  have hz (a b : Nat) : (s.outChan e).stalls a b = 0 := by
    simp [Chan.stalls, hn]
  have hi := hA e he 0 rfl A (by rw [hz]; omega)
  obtain ⟨tIn, _, _, htIn⟩ := (s.inChan e).exists_transferAt_of_count_lt
    (a := 0) (k := 0) (Nat.zero_le _) hi
  have ho := hL e he 0 tIn htIn (tIn + L) (by rw [hz]; omega)
  obtain ⟨tOut, _, _, htOut⟩ := (s.outChan e).exists_transferAt_of_count_lt
    (a := 0) (k := 0) (Nat.zero_le _) ho
  exact ⟨e, he, tIn, tOut, htIn, htOut⟩

end StreamLib
