import StreamLib.Proofs.Window
import StreamLib.Blocks.AxisRegister

namespace StreamLib

namespace Chan

variable {α : Type}

/-- The closed deadline window has length `(L + 1) * r`, so it contains
at least `L + 1` non-stall cycles under bounded backpressure. -/
theorem fair_deadline (c : Chan α) {r : Nat} (hf : c.NoLongStall r)
    (hr : 0 < r) (t L : Nat) :
    t + L + c.stalls t (t + (L * r + r - 1) + 1) ≤ t + (L * r + r - 1) := by
  have hlen : L * r + r - 1 + 1 = (L + 1) * r := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h := c.nonStalls_of_noLongStall hf t ((L + 1) * r)
  rw [Nat.mul_div_cancel _ hr] at h
  rw [show t + (L * r + r - 1) + 1 = t + (L + 1) * r by omega]
  omega

end Chan

namespace Stage

variable {σ α β : Type} {s : Stage σ α β}

/-- Acceptance analogue of the locked fairness-conditioned latency contract.
The first input transfer at or after the offer must occur within `G` cycles. -/
def FairAcceptBound (s : Stage σ α β) (r G : Nat) : Prop :=
  ∀ e, s.Admissible e → (s.outChan e).NoLongStall r → ∀ t, e.inValid t = true →
    ∃ tIn, t ≤ tIn ∧ tIn ≤ t + G ∧ (s.inChan e).TransferAt ((s.inChan e).count t) tIn

theorem latency_to_fair {L r : Nat} (h : s.LatencyBound L) (hr : 0 < r) :
    s.FairLatencyBound r (L * r + r - 1) := by
  intro e he hf k tIn hin
  have hcount := h e he k tIn hin _ ((s.outChan e).fair_deadline hf hr tIn L)
  obtain ⟨tOut, _, hlt, hout⟩ :=
    (s.outChan e).exists_transferAt_of_count_lt (a := 0) (by simp [Chan.count]) hcount
  exact ⟨tOut, by omega, hout⟩

theorem accept_to_fair {A r : Nat} (h : s.AcceptBound A) (hr : 0 < r) :
    s.FairAcceptBound r (A * r + r - 1) := by
  intro e he hf t hv
  have hcount := h e he t hv _ ((s.outChan e).fair_deadline hf hr t A)
  obtain ⟨tIn, hge, hlt, hin⟩ :=
    (s.inChan e).exists_transferAt_of_count_lt (Nat.le_refl _) hcount
  exact ⟨tIn, hge, by omega, hin⟩

/-- Both fairness-conditioned contracts are inhabited by a bypass, with a
fair admissible run that transfers the first item at cycle zero. -/
theorem fair_bounds_nonVacuous :
    let s := AxisRegister.bypass 0
    s.FairLatencyBound 1 0 ∧ s.FairAcceptBound 1 0 ∧
      ∃ e, s.Admissible e ∧ (s.outChan e).NoLongStall 1 ∧
        (s.inChan e).TransferAt 0 0 ∧ (s.outChan e).TransferAt 0 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro e _ _ k tIn hin
    exact ⟨tIn, Nat.le_refl _, hin⟩
  · intro e _ hf t hv
    obtain ⟨u, hge, hlt, hn⟩ := hf t
    have hu : u = t := by omega
    subst u
    have hr : e.outReady t = true := by
      simpa [Chan.stall, Stage.outChan, AxisRegister.bypass, hv] using hn
    refine ⟨t, Nat.le_refl _, Nat.le_refl _, ?_, rfl⟩
    simp [Chan.fire, Stage.inChan, AxisRegister.bypass, hv, hr]
  · let e : Env (BitVec 1) := ⟨fun _ => true, fun _ => 0, fun _ => true⟩
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · intro t _
      exact ⟨rfl, rfl⟩
    · intro t
      exact ⟨t, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

end Stage

end StreamLib
