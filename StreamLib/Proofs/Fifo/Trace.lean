import StreamLib.Proofs.Fifo.Abstract

namespace StreamLib

namespace Chan

variable {α : Type}

/-- Channel equality on control signals and all valid payloads. The locked
    channel definition permits arbitrary payloads on invalid cycles. -/
structure ValidEq (c d : Chan α) : Prop where
  valid : c.valid = d.valid
  ready : c.ready = d.ready
  data : ∀ t, c.valid t = true → c.data t = d.data t

theorem ValidEq.fire {c d : Chan α} (h : c.ValidEq d) (t : Nat) : c.fire t = d.fire t := by
  simp only [Chan.fire, h.valid, h.ready]

theorem ValidEq.stall {c d : Chan α} (h : c.ValidEq d) (t : Nat) : c.stall t = d.stall t := by
  simp only [Chan.stall, h.valid, h.ready]

theorem ValidEq.count {c d : Chan α} (h : c.ValidEq d) (t : Nat) : c.count t = d.count t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Chan.count, h.fire, ih]

theorem ValidEq.stallCount {c d : Chan α} (h : c.ValidEq d) (t : Nat) :
    c.stallCount t = d.stallCount t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Chan.stallCount, h.stall, ih]

theorem ValidEq.stalls {c d : Chan α} (h : c.ValidEq d) (a b : Nat) : c.stalls a b = d.stalls a b := by
  simp only [Chan.stalls, h.stallCount]

theorem ValidEq.transfers {c d : Chan α} (h : c.ValidEq d) (t : Nat) :
    c.transfers t = d.transfers t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Chan.transfers, Chan.transfers, ih, ← h.fire]
    cases hf : c.fire t with
    | false => rfl
    | true =>
      have hv := (Bool.and_eq_true_iff.mp hf).1
      simp [h.data t hv]

theorem ValidEq.transferAt {c d : Chan α} (h : c.ValidEq d) (k t : Nat) :
    c.TransferAt k t ↔ d.TransferAt k t := by
  simp only [Chan.TransferAt, h.fire, h.count]

theorem ValidEq.sourceStable {c d : Chan α} (h : c.ValidEq d) (hs : c.SourceStable) : d.SourceStable := by
  intro t ht
  have hc := hs t (by rw [h.stall]; exact ht)
  have hv : c.valid t = true := (Bool.and_eq_true_iff.mp (show c.stall t = true by rwa [h.stall])).1
  exact ⟨by rw [← h.valid]; exact hc.1, (h.data (t + 1) hc.1).symm.trans (hc.2.trans (h.data t hv))⟩

end Chan

namespace Stage

variable {σ τ α β : Type} {s : Stage σ α β} {s' : Stage τ α β}

/-- Trace equivalence allowing arbitrary invalid output payload. Input traces
    remain identical, so admissibility is preserved for the same environment. -/
def ValidObsEquiv (s : Stage σ α β) (s' : Stage τ α β) : Prop :=
  ∀ e, s.inChan e = s'.inChan e ∧ (s.outChan e).ValidEq (s'.outChan e)

/-- Normalize the unobservable invalid payload using a common value. -/
def maskInvalid (s : Stage σ α β) (fallback : β) : Stage σ α β :=
  { s with fwd := fun st v d =>
      let out := s.fwd st v d
      (out.1, if out.1 then out.2 else fallback) }

private theorem maskInvalid_state (s : Stage σ α β) (fallback : β) (e : Env α) (t : Nat) :
    (s.maskInvalid fallback).state e t = s.state e t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change s.next ((s.maskInvalid fallback).state e t) _ _ _ = s.next (s.state e t) _ _ _
    rw [ih]

private theorem maskInvalid_inChan {ρ : Type} (s : Stage ρ α β) (fallback : β) (e : Env α) :
    (s.maskInvalid fallback).inChan e = s.inChan e := by
  unfold Stage.inChan
  congr 1
  funext t
  change s.bwd ((s.maskInvalid fallback).state e t) _ _ _ = s.bwd (s.state e t) _ _ _
  rw [maskInvalid_state]

private theorem maskInvalid_outChan {ρ : Type} (s : Stage ρ α β) (fallback : β) (e : Env α) :
    (s.maskInvalid fallback).outChan e =
      { s.outChan e with data := fun t => if (s.outChan e).valid t then (s.outChan e).data t else fallback } := by
  unfold Stage.outChan
  congr 1
  · funext t
    change (s.fwd ((s.maskInvalid fallback).state e t) _ _).1 = (s.fwd (s.state e t) _ _).1
    rw [maskInvalid_state]
  · funext t
    change (if (s.fwd ((s.maskInvalid fallback).state e t) _ _).1 then
      (s.fwd ((s.maskInvalid fallback).state e t) _ _).2 else fallback) =
      (if (s.fwd (s.state e t) _ _).1 then (s.fwd (s.state e t) _ _).2 else fallback)
    rw [maskInvalid_state]

theorem obsEquiv_maskInvalid (h : s.ValidObsEquiv s') (fallback : β) :
    (s.maskInvalid fallback).ObsEquiv (s'.maskInvalid fallback) := by
  intro e
  have hi := (h e).1
  have ho := (h e).2
  refine ⟨by rw [maskInvalid_inChan, maskInvalid_inChan, hi], ?_⟩
  rw [maskInvalid_outChan, maskInvalid_outChan]
  have hd (t : Nat) : (if (s.outChan e).valid t then (s.outChan e).data t else fallback) =
      (if (s'.outChan e).valid t then (s'.outChan e).data t else fallback) := by
    rw [← ho.valid]
    split
    · exact ho.data t (by assumption)
    · rfl
  have hv := ho.valid
  have hr := ho.ready
  have hdata := funext hd
  cases h1 : s.outChan e
  cases h2 : s'.outChan e
  simp only [h1, h2] at hv hr hdata
  simpa using (And.intro hv (And.intro hr hdata))

theorem streamContract_of_validObsEquiv {C L A B : Nat} {F : List α → List β}
    (h : s.ValidObsEquiv s') (hc : StreamContract s F C L A B) : StreamContract s' F C L A B := by
  have hin (e : Env α) := (h e).1
  have ht (e : Env α) := (h e).2
  constructor
  · simpa only [Refines, Admissible, hin, (ht _).transfers] using hc.refines
  · simpa only [Capacity, Admissible, hin, (ht _).count] using hc.capacity
  · intro e he
    exact (ht e).sourceStable (hc.outStable e (by simpa only [Admissible, hin] using he))
  · simpa only [LatencyBound, Admissible, hin, (ht _).count, (ht _).stalls] using hc.latency
  · simpa only [AcceptBound, Admissible, hin, (ht _).stalls] using hc.accept
  · simpa only [StallBound, Admissible, hin, (ht _).stalls] using hc.stall
  · simpa only [NonVacuous, Admissible, hin, (ht _).transferAt] using hc.nonVacuous

theorem occupancyContract_of_validObsEquiv {C L0 : Nat}
    (h : s.ValidObsEquiv s') (hc : OccupancyContract s C L0) : OccupancyContract s' C L0 := by
  have hin (e : Env α) := (h e).1
  have ht (e : Env α) := (h e).2
  constructor
  · simpa only [Capacity, Admissible, hin, (ht _).count] using hc.capacity
  · simpa only [LatencyOccupancyBound, occupancy, Admissible, hin, (ht _).count, (ht _).stalls] using hc.latencyOcc
  · simpa only [NonVacuous, Admissible, hin, (ht _).transferAt] using hc.nonVacuous
  · simpa only [NonVacuousQueued, occupancy, Admissible, hin, (ht _).count, (ht _).transferAt] using hc.queued

#print axioms streamContract_of_validObsEquiv
#print axioms occupancyContract_of_validObsEquiv
#print axioms obsEquiv_maskInvalid
#print axioms Chan.ValidEq.fire
#print axioms Chan.ValidEq.stall
#print axioms Chan.ValidEq.count
#print axioms Chan.ValidEq.stallCount
#print axioms Chan.ValidEq.stalls
#print axioms Chan.ValidEq.transfers
#print axioms Chan.ValidEq.transferAt
#print axioms Chan.ValidEq.sourceStable

end Stage
end StreamLib
