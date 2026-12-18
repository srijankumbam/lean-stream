import StreamLib.Tactics

namespace StreamLib.Chan

variable {α : Type}

theorem count_succ (c : Chan α) (t : Nat) :
    c.count (t + 1) = c.count t + (if c.fire t then 1 else 0) := rfl

theorem count_mono (c : Chan α) {a b : Nat} (h : a ≤ b) : c.count a ≤ c.count b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (Nat.lt_succ_iff.mp hlt)
      stall_arith

theorem count_succ_le (c : Chan α) (t : Nat) :
    c.count (t + 1) ≤ c.count t + 1 := by
  rw [c.count_succ]
  split <;> omega

theorem count_le (c : Chan α) (t : Nat) : c.count t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have := c.count_succ_le t
    omega

theorem transfers_length (c : Chan α) : ∀ t, (c.transfers t).length = c.count t
  | 0 => rfl
  | t + 1 => by
    simp only [Chan.transfers, Chan.count, List.length_append, transfers_length c t]
    split <;> simp

theorem transfers_prefix_mono (c : Chan α) {a b : Nat} (h : a ≤ b) :
    c.transfers a <+: c.transfers b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]; exact List.prefix_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact List.prefix_refl _
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (List.prefix_append ..)

theorem stallCount_mono (c : Chan α) {a b : Nat} (h : a ≤ b) :
    c.stallCount a ≤ c.stallCount b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (Nat.lt_succ_iff.mp hlt)
      stall_arith

theorem stalls_add (c : Chan α) {a b d : Nat} (h₁ : a ≤ b) (h₂ : b ≤ d) :
    c.stalls a d = c.stalls a b + c.stalls b d := by
  have := c.stallCount_mono h₁
  have := c.stallCount_mono h₂
  stall_arith

theorem stalls_succ (c : Chan α) {t u : Nat} (h : t ≤ u) :
    c.stalls t (u + 1) = c.stalls t u + (if c.stall u then 1 else 0) := by
  have := c.stallCount_mono h
  stall_arith

theorem stalls_le_len (c : Chan α) (a b : Nat) : c.stalls a b ≤ b - a := by
  induction b with
  | zero => simp [Chan.stalls, Chan.stallCount]
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [c.stalls_succ h]
      split <;> omega
    · have := c.stallCount_mono (show b + 1 ≤ a by omega)
      stall_arith

theorem count_lt_of_transferAt (c : Chan α) {k t b : Nat}
    (ht : c.TransferAt k t) (hb : t < b) : k < c.count b := by
  obtain ⟨hf, hk⟩ := ht
  have hm := c.count_mono (show t + 1 ≤ b by omega)
  simp only [c.count_succ, hf, ite_true] at hm
  omega

theorem transferAt_unique (c : Chan α) {k t u : Nat}
    (ht : c.TransferAt k t) (hu : c.TransferAt k u) : t = u := by
  rcases Nat.lt_trichotomy t u with h | h | h
  · have := c.count_lt_of_transferAt ht h
    have := hu.2
    omega
  · exact h
  · have := c.count_lt_of_transferAt hu h
    have := ht.2
    omega

theorem exists_transferAt_of_count_lt (c : Chan α) {a b k : Nat}
    (h₁ : c.count a ≤ k) (h₂ : k < c.count b) :
    ∃ t, a ≤ t ∧ t < b ∧ c.TransferAt k t := by
  induction b with
  | zero => simp [Chan.count] at h₂
  | succ b ih =>
    by_cases h : k < c.count b
    · obtain ⟨t, hat, htb, ht⟩ := ih h
      exact ⟨t, hat, by omega, ht⟩
    · have hab : a ≤ b := by
        apply Nat.le_of_not_gt
        intro hnot
        have := c.count_mono (show b + 1 ≤ a by omega)
        omega
      rw [c.count_succ] at h₂
      cases hf : c.fire b with
      | false => simp [hf] at h₂; omega
      | true =>
        simp [hf] at h₂
        exact ⟨b, hab, by omega, hf, by omega⟩

/-- Read transfer index `k` in any trace extending beyond its firing cycle. -/
theorem transfers_getElem (c : Chan α) {k t b : Nat}
    (ht : c.TransferAt k t) (hb : t < b) :
    (c.transfers b)[k]'(by rw [transfers_length]; exact c.count_lt_of_transferAt ht hb) =
      c.data t := by
  have hprefix := c.transfers_prefix_mono (show t + 1 ≤ b by omega)
  have hk := c.count_lt_of_transferAt ht (show t < t + 1 by omega)
  rw [← c.transfers_length] at hk
  rw [hprefix.getElem hk |>.symm]
  obtain ⟨hf, hc⟩ := ht
  simp only [Chan.transfers, hf, ite_true]
  rw [List.getElem_append_right (by rw [transfers_length, hc]; exact Nat.le_refl _)]
  simp [transfers_length, hc]

/-- An equal count at the ends of a window rules out any firing cycle within it. -/
theorem fire_false_of_count_le (c : Chan α) {a b u : Nat}
    (h : c.count b ≤ c.count a) (ha : a ≤ u) (hb : u < b) : c.fire u = false := by
  cases hf : c.fire u with
  | false => rfl
  | true =>
    have h₁ := c.count_mono ha
    have h₂ := c.count_lt_of_transferAt (k := c.count u) ⟨hf, rfl⟩ hb
    omega

theorem sourceStable_burst (c : Chan α) (hs : c.SourceStable) {t u : Nat}
    (hv : c.valid t = true) (hno : ∀ s, t ≤ s → s < u → c.fire s = false) :
    ∀ s, t ≤ s → s ≤ u → c.valid s = true ∧ c.data s = c.data t := by
  intro s hts hsu
  induction s with
  | zero =>
    have : t = 0 := by omega
    subst t
    exact ⟨hv, rfl⟩
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hts with heq | hlt
    · rw [heq] at hv
      exact ⟨hv, congrArg c.data heq.symm⟩
    · obtain ⟨hvs, hds⟩ := ih (by omega) (by omega)
      have hf := hno s (by omega) (by omega)
      have hstall : c.stall s = true := by
        simp [Chan.fire, hvs] at hf
        simp [Chan.stall, hvs, hf]
      obtain ⟨hv', hd'⟩ := hs s hstall
      exact ⟨hv', hd'.trans hds⟩

end StreamLib.Chan
