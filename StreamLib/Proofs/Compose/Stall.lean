import StreamLib.Proofs.Seq.Basic
import StreamLib.Proofs.Window

namespace StreamLib

/-- Linear composition of stall-relative progress and cumulative stalls. -/
theorem seqLatencyStall : SeqLatencyStallStatement := by
  intro σ τ α β γ a b La Aa Ba Lb Bb hs haL haA hbL hbB
  refine ⟨?_, ?_, ?_⟩
  · intro e he k tIn hin T hT
    have hea := a.seq_midEnv_admissible b e he
    have heb := a.seq_mid_admissible b e hs he
    rw [a.seq_inChan b e] at hin
    rw [a.seq_outChan b e] at hT ⊢
    have hmid := hbB (a.bEnv b e) heb tIn (T + 1)
    have hcount := haL (a.midEnv b e) hea k tIn hin T (by
      rw [a.seq_mid b e]
      omega)
    -- The composite deadline guarantees the middle transfer exists by T.
    obtain ⟨t1, _, ht1, hfire⟩ := (a.outChan (a.midEnv b e)).exists_transferAt_of_count_lt
      (a := 0) (Nat.zero_le _) hcount
    have hfireB := hfire
    rw [a.seq_mid b e] at hfireB
    apply hbL (a.bEnv b e) heb k t1 hfireB T
    by_cases horder : tIn ≤ t1
    · have htime := Stage.fireTime_le_of_latency haL hea hin hfire
      rw [a.seq_mid b e] at htime
      have hstall := hbB (a.bEnv b e) heb tIn t1
      have hadd := (b.outChan (a.bEnv b e)).stalls_add horder (Nat.le_of_lt ht1)
      omega
    · -- A spurious middle transfer may predate the input transfer.
      have hle : t1 ≤ tIn := by omega
      have hlen := (b.outChan (a.bEnv b e)).stalls_le_len t1 tIn
      have hadd := (b.outChan (a.bEnv b e)).stalls_add hle (show tIn ≤ T + 1 by omega)
      omega
  · intro e he t hv T hT
    have hea := a.seq_midEnv_admissible b e he
    have heb := a.seq_mid_admissible b e hs he
    rw [a.seq_outChan b e] at hT
    rw [a.seq_inChan b e]
    have hstall := hbB (a.bEnv b e) heb t (T + 1)
    apply haA (a.midEnv b e) hea t hv T
    rw [a.seq_mid b e]
    omega
  · intro haB e he u v
    have hea := a.seq_midEnv_admissible b e he
    have heb := a.seq_mid_admissible b e hs he
    have h₁ := haB (a.midEnv b e) hea u v
    have h₂ := hbB (a.bEnv b e) heb u v
    rw [a.seq_mid b e] at h₁
    rw [a.seq_inChan b e, a.seq_outChan b e]
    omega

/-- Full contract composition, including the progress witness. -/
theorem seqContract : SeqContractStatement := by
  intro σ τ α β γ a b F G Ca La Aa Ba Cb Lb Ab Bb hα hG ha hb
  obtain ⟨hL, hA, hB⟩ := seqLatencyStall σ τ α β γ a b La Aa Ba Lb Bb
    ha.outStable ha.latency ha.accept hb.latency hb.stall
  exact {
    refines := seqRefines σ τ α β γ a b F G ha.refines hb.refines ha.outStable hG
    capacity := seqCapacity σ τ α β γ a b Ca Cb ha.outStable ha.capacity hb.capacity
    outStable := seqOutStable σ τ α β γ a b ha.outStable hb.outStable
    latency := hL
    accept := hA
    stall := hB ha.stall
    nonVacuous := nonVacuousOfBounds (σ × τ) α γ (a.seq b) _ _ hα hL hA }

end StreamLib
