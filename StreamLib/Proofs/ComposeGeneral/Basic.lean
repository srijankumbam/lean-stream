import StreamLib.Proofs.Seq.Basic
import StreamLib.Proofs.Window

namespace StreamLib

namespace Stage

variable {σ α β : Type} {s : Stage σ α β} {e : Env α} {A : Nat}

/-- A window with no input transfers contains at most one waiting offer's
    worth of input stalls. Skip cycles before the first stall, then use the
    acceptance deadline for that offer. -/
private theorem stalls_of_no_fire (hA : s.AcceptBound A) (he : s.Admissible e)
    (l n : Nat) (hno : ∀ u, l ≤ u → u < l + n → (s.inChan e).fire u = false) :
    (s.inChan e).stalls l (l + n) ≤ A + (s.outChan e).stalls l (l + n) := by
  induction n generalizing l with
  | zero => simp [Chan.stalls]
  | succ n ih =>
    by_cases hs : (s.inChan e).stall l = true
    · have hv : e.inValid l = true := by
        have hsignals : (s.inChan e).valid l = true ∧ (s.inChan e).ready l = false := by
          simpa [Chan.stall] using hs
        exact hsignals.1
      have hcount : (s.inChan e).count (l + (n + 1)) = (s.inChan e).count l := by
        apply Nat.le_antisymm
        · apply Nat.le_of_not_gt
          intro hlt
          obtain ⟨u, hlu, hu, hf⟩ := (s.inChan e).exists_transferAt_of_count_lt
            (Nat.le_refl _) hlt
          have hfire := hf.1
          rw [hno u hlu hu] at hfire
          contradiction
        · exact (s.inChan e).count_mono (by omega)
      have hlen : n + 1 ≤ A + (s.outChan e).stalls l (l + (n + 1)) := by
        apply Nat.le_of_not_gt
        intro hgt
        have hp := hA e he l hv (l + n) (by
          rw [show l + n + 1 = l + (n + 1) by omega]
          omega)
        rw [show l + n + 1 = l + (n + 1) by omega, hcount] at hp
        omega
      have := (s.inChan e).stalls_le_len l (l + (n + 1))
      omega
    · have hz : (s.inChan e).stalls l (l + 1) = 0 := by
        rw [(s.inChan e).stalls_succ (Nat.le_refl l)]
        simp [Chan.stalls, hs]
      have hrest := ih (l + 1) (by
        intro u hu hu'
        exact hno u (by omega) (by omega))
      have hi := (s.inChan e).stalls_add (show l ≤ l + 1 by omega)
        (show l + 1 ≤ l + (n + 1) by omega)
      have ho := (s.outChan e).stalls_add (show l ≤ l + 1 by omega)
        (show l + 1 ≤ l + (n + 1) by omega)
      rw [show l + 1 + n = l + (n + 1) by omega] at hrest
      omega

/-- Partition at the last input transfer. Each completed offer, and at most
    one unfinished offer, costs at most A additional stall cycles. -/
private theorem stalls_of_bursts (hA : s.AcceptBound A) (he : s.Admissible e)
    (l r : Nat) (hlr : l ≤ r) :
    (s.inChan e).stalls l r ≤ (s.outChan e).stalls l r +
      ((s.inChan e).count r - (s.inChan e).count l + 1) * A := by
  induction r using Nat.strongRecOn generalizing l with
  | ind r ih =>
    by_cases hcount : (s.inChan e).count r ≤ (s.inChan e).count l
    · have hno := stalls_of_no_fire hA he l (r - l) (by
        intro u hu hu'
        exact (s.inChan e).fire_false_of_count_le hcount hu (by omega))
      rw [show l + (r - l) = r by omega] at hno
      simp [Nat.sub_eq_zero_of_le hcount]
      omega
    · have hlt : (s.inChan e).count l < (s.inChan e).count r := by omega
      obtain ⟨t, hlt', htr, ht⟩ := (s.inChan e).exists_transferAt_of_count_lt
        (a := l) (b := r) (k := (s.inChan e).count r - 1) (by omega) (by omega)
      have hct : (s.inChan e).count (t + 1) = (s.inChan e).count r := by
        simp only [Chan.count_succ, ht.1, ht.2, ite_true]
        omega
      have hs : (s.inChan e).stall t = false := by
        have hsignals : (s.inChan e).valid t = true ∧ (s.inChan e).ready t = true := by
          simpa [Chan.fire] using ht.1
        simp [Chan.stall, hsignals.2]
      have hp := ih t htr l hlt'
      have hn := stalls_of_no_fire hA he (t + 1) (r - (t + 1)) (by
        intro u hu hu'
        exact (s.inChan e).fire_false_of_count_le (b := r) (by omega) hu (by omega))
      rw [show t + 1 + (r - (t + 1)) = r by omega] at hn
      have hi₁ := (s.inChan e).stalls_succ hlt'
      simp [hs] at hi₁
      have hi₂ := (s.inChan e).stalls_add (show l ≤ t + 1 by omega)
        (show t + 1 ≤ r by omega)
      have ho₁ := (s.outChan e).stalls_add hlt' (show t ≤ r by omega)
      have ho₂ := (s.outChan e).stalls_add (show t ≤ t + 1 by omega) (show t + 1 ≤ r by omega)
      have hd : (s.inChan e).count r - (s.inChan e).count l + 1 =
          ((s.inChan e).count t - (s.inChan e).count l + 1) + 1 := by
        have := (s.inChan e).count_mono hlt'
        have := ht.2
        omega
      rw [hd, Nat.add_mul, Nat.one_mul]
      omega

/-- If the window starts with a transfer, that cycle incurs no input stall.
    Thus the burst budget can start counting after its first cycle. -/
private theorem stalls_of_bursts_after_first (hA : s.AcceptBound A) (he : s.Admissible e)
    (l r : Nat) (hlr : l < r) :
    (s.inChan e).stalls l r ≤ (s.outChan e).stalls l r +
      ((s.inChan e).count r - (s.inChan e).count (l + 1) + 1) * A := by
  cases hf : (s.inChan e).fire l with
  | false =>
    have h := stalls_of_bursts hA he l r (by omega)
    simpa [Chan.count_succ, hf] using h
  | true =>
    have hs : (s.inChan e).stall l = false := by
      have hsignals : (s.inChan e).valid l = true ∧ (s.inChan e).ready l = true := by
        simpa [Chan.fire] using hf
      simp [Chan.stall, hsignals.2]
    have hz : (s.inChan e).stalls l (l + 1) = 0 := by
      rw [(s.inChan e).stalls_succ (Nat.le_refl l)]
      simp [Chan.stalls, hs]
    have h := stalls_of_bursts hA he (l + 1) r (by omega)
    have hi := (s.inChan e).stalls_add (show l ≤ l + 1 by omega) (show l + 1 ≤ r by omega)
    have ho := (s.outChan e).stalls_add (show l ≤ l + 1 by omega) (show l + 1 ≤ r by omega)
    omega

end Stage

theorem seqLatencyGeneral : SeqLatencyGeneralStatement := by
  intro σ τ α β γ a b Ca La Aa Lb Ab hNS hC hS hLa hAa hLb hAb
  constructor
  · intro e he k t hin T hT
    rw [a.seq_inChan b e] at hin
    rw [a.seq_outChan b e] at hT ⊢
    have ha := a.seq_midEnv_admissible b e he
    have hb := a.seq_mid_admissible b e hS he
    have hmid := a.seq_mid b e
    have hinput : (a.inChan (a.midEnv b e)).count (t + 1) = k + 1 := by
      simp [Chan.count_succ, hin.1, hin.2]
    have hcap := hC (a.midEnv b e) ha (t + 1)
    rw [hinput, hmid] at hcap
    have hbudget (r : Nat) (hr : t < r)
        (hk : (b.inChan (a.bEnv b e)).count r ≤ k) :
        (b.inChan (a.bEnv b e)).stalls t r ≤
          (b.outChan (a.bEnv b e)).stalls t r + Ca * Ab := by
      have h := Stage.stalls_of_bursts_after_first hAb hb t r hr
      have hm := (b.inChan (a.bEnv b e)).count_mono (show t + 1 ≤ r by omega)
      have hn : (b.inChan (a.bEnv b e)).count r -
          (b.inChan (a.bEnv b e)).count (t + 1) + 1 ≤ Ca := by omega
      have hmul := Nat.mul_le_mul_right Ab hn
      omega
    have hstart : (b.inChan (a.bEnv b e)).count t ≤ k := by
      have h := hNS (a.midEnv b e) ha t
      rw [hmid, hin.2] at h
      exact h
    by_cases hdone : k < (b.inChan (a.bEnv b e)).count (T + 1)
    · obtain ⟨u, htu, huT, hu⟩ := (b.inChan (a.bEnv b e)).exists_transferAt_of_count_lt
        hstart hdone
      have htime : u ≤ t + La + Ca * Ab + (b.outChan (a.bEnv b e)).stalls t u := by
        by_cases hu' : t < u
        · have h := Stage.fireTime_le_of_latency hLa ha hin
            (show (a.outChan (a.midEnv b e)).TransferAt k u by rwa [hmid])
          rw [hmid] at h
          have hstall := hbudget u hu' (by rw [hu.2]; exact Nat.le_refl k)
          omega
        · omega
      have hadd := (b.outChan (a.bEnv b e)).stalls_add htu (show u ≤ T + 1 by omega)
      exact hLb (a.bEnv b e) hb k u hu T (by omega)
    · have hs := hbudget (T + 1) (by omega) (by omega)
      have himpossible := hLa (a.midEnv b e) ha k t hin T (by
        rw [hmid]
        omega)
      rw [hmid] at himpossible
      omega
  · intro e he t hv T hT
    rw [a.seq_inChan b e]
    rw [a.seq_outChan b e] at hT
    have ha := a.seq_midEnv_admissible b e he
    have hb := a.seq_mid_admissible b e hS he
    have hmid := a.seq_mid b e
    apply Nat.lt_of_not_ge
    intro hnot
    have hcap := hC (a.midEnv b e) ha t
    have hns := hNS (a.midEnv b e) ha (T + 1)
    rw [hmid] at hcap hns
    have hbursts : (b.inChan (a.bEnv b e)).count (T + 1) -
        (b.inChan (a.bEnv b e)).count t + 1 ≤ Ca + 1 := by omega
    have hmul := Nat.mul_le_mul_right Ab hbursts
    have hstall := Stage.stalls_of_bursts hAb hb t (T + 1) (by omega)
    have h := hAa (a.midEnv b e) ha t hv T (by
      rw [hmid]
      omega)
    omega

/-- The composed progress contracts ensure an actual transfer whenever the
    input type is inhabited. -/
theorem seqLatencyGeneral_nonVacuous {σ τ α β γ : Type}
    (a : Stage σ α β) (b : Stage τ β γ) (Ca La Aa Lb Ab : Nat)
    (hα : Nonempty α) (hNS : a.NoSpurious) (hC : a.Capacity Ca)
    (hS : a.OutStable) (hLa : a.LatencyBound La) (hAa : a.AcceptBound Aa)
    (hLb : b.LatencyBound Lb) (hAb : b.AcceptBound Ab) :
    (a.seq b).NonVacuous := by
  obtain ⟨hL, hA⟩ := seqLatencyGeneral σ τ α β γ a b Ca La Aa Lb Ab
    hNS hC hS hLa hAa hLb hAb
  exact nonVacuousOfBounds (σ × τ) α γ (a.seq b) (La + Lb + Ca * Ab)
    (Aa + (Ca + 1) * Ab) hα hL hA

end StreamLib
