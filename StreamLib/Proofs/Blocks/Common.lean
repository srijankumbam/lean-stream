import StreamLib.Proofs.Window
import StreamLib.Proofs.StateEquations

namespace StreamLib.SmallBuffer

variable {σ α : Type} {s : Stage σ α α} {C L : Nat}

/-- A run's outstanding words, oldest first, together with its cycle-local
    safety and progress facts. The length bound concerns the pre-edge queue. -/
structure Run (s : Stage σ α α) (e : Env α) (C L : Nat) where
  queue : Nat → List α
  empty : queue 0 = []
  step : ∀ t,
    queue t ++ (if (s.inChan e).fire t then [(s.inChan e).data t] else []) =
      (if (s.outChan e).fire t then [(s.outChan e).data t] else []) ++ queue (t + 1)
  capacity : ∀ t, (queue t).length ≤ C
  pending : ∀ t, queue t ≠ [] → (s.outChan e).valid t = true
  latency : ∀ t, (s.inChan e).fire t = true →
    (queue t).length + 1 ≤ L + (if (s.outChan e).fire t then 1 else 0) +
      (if (s.outChan e).stall t then 1 else 0)
  accept : ∀ t, (s.inChan e).stall t = true → (s.outChan e).stall t = false →
    (s.inChan e).ready (t + 1) = true

variable {e : Env α}

theorem Run.transfers_eq (h : Run s e C L) (t : Nat) :
    (s.inChan e).transfers t = (s.outChan e).transfers t ++ h.queue t := by
  induction t with
  | zero => simp [Chan.transfers, h.empty]
  | succ t ih =>
    simp only [Chan.transfers, ih, List.append_assoc]
    rw [h.step t]

theorem Run.count_eq (h : Run s e C L) (t : Nat) :
    (s.inChan e).count t = (s.outChan e).count t + (h.queue t).length := by
  have hl := congrArg List.length (h.transfers_eq t)
  simpa only [List.length_append, Chan.transfers_length] using hl

theorem refines (h : ∀ e, s.Admissible e → Run s e C L) : s.Refines id := by
  intro e he t
  exact ⟨(h e he).queue t, (h e he).transfers_eq t |>.symm⟩

theorem capacity (h : ∀ e, s.Admissible e → Run s e C L) : s.Capacity C := by
  intro e he t
  rw [(h e he).count_eq t]
  exact Nat.add_le_add_left ((h e he).capacity t) _

theorem noSpurious (h : ∀ e, s.Admissible e → Run s e C L) : s.NoSpurious := by
  intro e he t
  rw [(h e he).count_eq t]
  omega

/-- While the target is still pending, a non-stall cycle emits an item. -/
theorem latency (h : ∀ e, s.Admissible e → Run s e C L) : s.LatencyBound L := by
  intro e he k t hin T hT
  let q := h e he
  obtain ⟨hf, hk⟩ := hin
  have hfirst := q.latency t hf
  have hcount := q.count_eq t
  have hinput : (s.inChan e).count (t + 1) = k + 1 := by
    rw [Chan.count_succ, hf, hk]
    rfl
  apply Nat.lt_of_not_ge
  intro hnot
  have hwindow : ∀ n, t + 1 ≤ n → n ≤ T + 1 →
      n - t + (q.queue t).length ≤ L + ((s.outChan e).count n - (s.outChan e).count t) +
        (s.outChan e).stalls t n := by
    intro n hn hnt
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Chan.stalls_succ _ (show t ≤ n by omega), Chan.count_succ]
      by_cases hn' : n = t
      · subst n
        simp only [Chan.stalls, Nat.sub_self, Nat.zero_add]
        omega
      · have hprev := ih (by omega) (by omega)
        have hci := (s.inChan e).count_mono (show t + 1 ≤ n by omega)
        have hco := (s.outChan e).count_mono (show n ≤ T + 1 by omega)
        have hqn := q.count_eq n
        have hvalid := q.pending n (by
          intro hnil
          simp [hnil] at hqn
          omega)
        have hm := (s.outChan e).count_mono (show t ≤ n by omega)
        have hsignals : (if (s.outChan e).fire n then 1 else 0) +
            (if (s.outChan e).stall n then 1 else 0) = 1 := by
          simp only [Chan.fire, Chan.stall, hvalid, Bool.true_and]
          bool_cases (s.outChan e).ready n
        omega
  have hw := hwindow (T + 1) (by omega) (by omega)
  have hm := (s.outChan e).count_mono (show t ≤ T + 1 by omega)
  omega

theorem accept (h : ∀ e, s.Admissible e → Run s e C L) : s.AcceptBound 1 := by
  apply Stage.accept_of_window
  intro e he t hv n hno
  have hstall : ∀ u, t ≤ u → u + 1 < t + n → (s.outChan e).stall u = true := by
    intro u hu hub
    have hvu := ((s.inChan e).sourceStable_burst he
      (show (s.inChan e).valid t = true from hv)
      (u := t + n) hno u hu (by omega)).1
    have hvnext := ((s.inChan e).sourceStable_burst he
      (show (s.inChan e).valid t = true from hv)
      (u := t + n) hno (u + 1) (by omega) (by omega)).1
    have hsu : (s.inChan e).stall u = true := by
      have hf := hno u hu (by omega)
      simp [Chan.fire, hvu] at hf
      simp [Chan.stall, hvu, hf]
    cases hout : (s.outChan e).stall u with
    | true => rfl
    | false =>
      have hr := (h e he).accept u hsu hout
      have hf := hno (u + 1) (by omega) hub
      simp [Chan.fire, hvnext, hr] at hf
  have hall : ∀ m, m < n → (s.outChan e).stalls t (t + m) = m := by
    intro m hm
    induction m with
    | zero => simp [Chan.stalls]
    | succ m ih =>
      change (s.outChan e).stalls t (t + m + 1) = m + 1
      rw [Chan.stalls_succ _ (by omega), ih (by omega),
        hstall (t + m) (by omega) (by omega)]
      rfl
  cases n with
  | zero => omega
  | succ n =>
    change n + 1 ≤ 1 + (s.outChan e).stalls t (t + n + 1)
    rw [Chan.stalls_succ _ (by omega), hall n (by omega)]
    omega

/-- A one-bit potential pays for excess input stalls. -/
theorem stall_of_potential (p : Env α → Nat → Nat)
    (hp : ∀ e, s.Admissible e → ∀ t, p e t ≤ 1)
    (hstep : ∀ e, s.Admissible e → ∀ t,
      (if (s.inChan e).stall t then 1 else 0) + p e (t + 1) ≤
      (if (s.outChan e).stall t then 1 else 0) + p e t) : s.StallBound 1 := by
  intro e he a b
  by_cases hab : a ≤ b
  · have hw : (s.inChan e).stalls a b + p e b ≤
        (s.outChan e).stalls a b + p e a := by
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst a
        simp [Chan.stalls]
      | succ b ih =>
        by_cases h : a ≤ b
        · rw [Chan.stalls_succ _ h, Chan.stalls_succ _ h]
          have := ih h
          have := hstep e he b
          omega
        · have : a = b + 1 := by omega
          subst a
          simp [Chan.stalls]
    have := hp e he a
    omega
  · have := (s.inChan e).stallCount_mono (show b ≤ a by omega)
    stall_arith

/-- An always-valid constant source and always-ready sink witness progress. -/
theorem nonVacuous (d : α) (ha : s.AcceptBound C) (hl : s.LatencyBound L) :
    s.NonVacuous := by
  let e : Env α := ⟨fun _ => true, fun _ => d, fun _ => true⟩
  have he : s.Admissible e := fun _ _ => ⟨rfl, rfl⟩
  have hs : ∀ t, (s.outChan e).stallCount t = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Chan.stallCount, ih]
      simp [Chan.stall, Stage.outChan, e]
  have hz : ∀ a b, (s.outChan e).stalls a b = 0 := by
    intro a b
    simp [Chan.stalls, hs]
  have hi := ha e he 0 rfl C (by simp [hz])
  obtain ⟨t, _, _, ht⟩ := (s.inChan e).exists_transferAt_of_count_lt
    (a := 0) (k := 0) (Nat.le_refl _) hi
  have ho := hl e he 0 t ht (t + L) (by simp [hz])
  obtain ⟨u, _, _, hu⟩ := (s.outChan e).exists_transferAt_of_count_lt
    (a := 0) (k := 0) (Nat.le_refl _) ho
  exact ⟨e, he, t, u, ht, hu⟩

end StreamLib.SmallBuffer
