import StreamLib.Proofs.Chan
import StreamLib.Spec.Contracts

namespace StreamLib.Chan

variable {α β : Type}

/-- Pointwise inclusion of firing cycles implies inclusion of cumulative counts. -/
theorem fire_imp_count_le (c : Chan α) (c' : Chan β)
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

/-- A window containing a non-stall cycle cannot be entirely stalls. -/
theorem stalls_lt_len_of_nonStall (c : Chan α) {a b u : Nat}
    (ha : a ≤ u) (hb : u < b) (hf : c.stall u = false) :
    c.stalls a b < b - a := by
  have h₁ := c.stalls_add ha (show u ≤ b by omega)
  have h₂ := c.stalls_add (show u ≤ u + 1 by omega) (show u + 1 ≤ b by omega)
  have h₃ := c.stalls_succ (t := u) (u := u) (Nat.le_refl u)
  simp [Chan.stalls, hf] at h₃
  have hzero : c.stalls u (u + 1) = 0 := h₃
  have h₄ := c.stalls_le_len a u
  have h₅ := c.stalls_le_len (u + 1) b
  omega

/-- Each full block of `r` cycles contributes at least one non-stall cycle. -/
theorem nonStalls_of_noLongStall (c : Chan α) {r : Nat}
    (h : c.NoLongStall r) (a n : Nat) : n / r ≤ n - c.stalls a (a + n) := by
  have hblocks : ∀ q : Nat, c.stalls a (a + q * r) + q ≤ q * r := by
    intro q
    induction q with
    | zero => simp [Chan.stalls]
    | succ q ih =>
      obtain ⟨u, hu, hu', hf⟩ := h (a + q * r)
      have hlt := c.stalls_lt_len_of_nonStall hu hu' hf
      have hadd := c.stalls_add (show a ≤ a + q * r by omega)
        (show a + q * r ≤ a + q * r + r by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc a (q * r) r]
      omega
  have hqr := Nat.div_mul_le_self n r
  have hq := hblocks (n / r)
  have hadd := c.stalls_add (show a ≤ a + n / r * r by omega)
    (show a + n / r * r ≤ a + n by omega)
  have hrest := c.stalls_le_len (a + n / r * r) (a + n)
  omega

end StreamLib.Chan

namespace StreamLib.Stage

variable {σ α β : Type} {s : Stage σ α β}

/-- Read the latency contract at the cycle immediately before the indexed output transfer. -/
theorem fireTime_le_of_latency {L : Nat} {e : Env α} {k tIn tOut : Nat}
    (h : s.LatencyBound L) (he : s.Admissible e)
    (hin : (s.inChan e).TransferAt k tIn) (hout : (s.outChan e).TransferAt k tOut) :
    tOut ≤ tIn + L + (s.outChan e).stalls tIn tOut := by
  apply Nat.le_of_not_gt
  intro hgt
  have hdeadline := h e he k tIn hin (tOut - 1) (by
    rw [show tOut - 1 + 1 = tOut by omega]
    omega)
  rw [show tOut - 1 + 1 = tOut by omega, hout.2] at hdeadline
  omega

/-- Read the acceptance contract at the cycle immediately before the first input transfer
    at or after an offer at `t` (index `count t`). -/
theorem fireTime_le_of_accept {A : Nat} {e : Env α} {t tIn : Nat}
    (h : s.AcceptBound A) (he : s.Admissible e) (hv : e.inValid t = true)
    (hin : (s.inChan e).TransferAt ((s.inChan e).count t) tIn) :
    tIn ≤ t + A + (s.outChan e).stalls t tIn := by
  apply Nat.le_of_not_gt
  intro hgt
  have hdeadline := h e he t hv (tIn - 1) (by
    rw [show tIn - 1 + 1 = tIn by omega]
    omega)
  rw [show tIn - 1 + 1 = tIn by omega, hin.2] at hdeadline
  omega

/-- Acceptance follows from a bound on non-stall cycles spent waiting for input fire. -/
theorem accept_of_window (A : Nat)
    (h : ∀ e, s.Admissible e → ∀ t, e.inValid t = true → ∀ n,
      (∀ u, t ≤ u → u < t + n → (s.inChan e).fire u = false) →
      n ≤ A + (s.outChan e).stalls t (t + n)) : s.AcceptBound A := by
  intro e he t hv T hT
  apply Nat.lt_of_not_ge
  intro hnot
  have hno : ∀ u, t ≤ u → u < t + (T + 1 - t) → (s.inChan e).fire u = false := by
    intro u ha hb
    exact (s.inChan e).fire_false_of_count_le hnot ha (by omega)
  have hw := h e he t hv (T + 1 - t) hno
  rw [show t + (T + 1 - t) = T + 1 by omega] at hw
  omega

/-- Latency follows from a bound on non-stall cycles spent waiting for the indexed output.
    Earlier output transfers may occur within this waiting window. -/
theorem latency_of_window (L : Nat)
    (h : ∀ e, s.Admissible e → ∀ k tIn, (s.inChan e).TransferAt k tIn → ∀ n,
      (∀ u, tIn ≤ u → u < tIn + n → ¬ (s.outChan e).TransferAt k u) →
      n ≤ L + (s.outChan e).stalls tIn (tIn + n)) : s.LatencyBound L := by
  intro e he k tIn hin T hT
  apply Nat.lt_of_not_ge
  intro hnot
  have hno : ∀ u, tIn ≤ u → u < tIn + (T + 1 - tIn) →
      ¬ (s.outChan e).TransferAt k u := by
    intro u _ hb hu
    have := (s.outChan e).count_lt_of_transferAt hu (show u < T + 1 by omega)
    omega
  have hw := h e he k tIn hin (T + 1 - tIn) hno
  rw [show tIn + (T + 1 - tIn) = T + 1 by omega] at hw
  omega

/-- Simultaneous matching of each input fire by an output fire suffices for zero latency. -/
theorem latency0_of_fire
    (h : ∀ e t, (s.inChan e).fire t = true → (s.outChan e).fire t = true) :
    s.LatencyBound 0 := by
  intro e _ k tIn ⟨hf, hk⟩ T hT
  have hle := (s.inChan e).fire_imp_count_le (s.outChan e) (h e) tIn
  have hout : (s.outChan e).count (tIn + 1) = (s.outChan e).count tIn + 1 := by
    simp [Chan.count, h e tIn hf]
  have hmono := (s.outChan e).count_mono (show tIn + 1 ≤ T + 1 by omega)
  omega

theorem capacity0_of_fire
    (h : ∀ e t, (s.inChan e).fire t = true → (s.outChan e).fire t = true) :
    s.Capacity 0 := by
  intro e _ t
  have := (s.inChan e).fire_imp_count_le (s.outChan e) (h e) t
  omega

end StreamLib.Stage
