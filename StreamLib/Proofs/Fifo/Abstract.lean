import StreamLib.Proofs.Blocks.Common
import StreamLib.Proofs.Seq.Basic
import StreamLib.Spec.FifoOccupancy

namespace StreamLib

theorem occupancyToLatency : OccupancyToLatencyStatement := by
  intro σ α β s L0 n hocc hcap e he k tIn htr T hT
  apply hocc e he k tIn htr T
  have hc := hcap e he tIn
  unfold Stage.occupancy
  omega

namespace Stage

theorem occupancyContract_of_obsEquiv {σ τ α β : Type}
    {s : Stage σ α β} {s' : Stage τ α β} {C L0 : Nat}
    (h : s.ObsEquiv s') (hc : OccupancyContract s C L0) : OccupancyContract s' C L0 := by
  have hin (e : Env α) := (h e).1
  have hout (e : Env α) := (h e).2
  constructor
  · simpa only [Capacity, Admissible, hin, hout] using hc.capacity
  · simpa only [LatencyOccupancyBound, occupancy, Admissible, hin, hout] using hc.latencyOcc
  · simpa only [NonVacuous, Admissible, hin, hout] using hc.nonVacuous
  · simpa only [NonVacuousQueued, occupancy, Admissible, hin, hout] using hc.queued

end Stage

namespace SmallBuffer

variable {σ α : Type} {s : Stage σ α α} {C L : Nat}

/-- An eager queue charges only the initial acceptance edge and the words
    already ahead of the new item. Pending cycles either transfer or stall. -/
theorem latencyOccupancy (h : ∀ e, s.Admissible e → Run s e C L) :
    s.LatencyOccupancyBound 1 := by
  intro e he k t ht T hd
  let q := h e he
  have hc := q.count_eq t
  have hi : (s.inChan e).count (t + 1) = k + 1 := by
    rw [Chan.count_succ, ht.1, ht.2]
    rfl
  apply Nat.lt_of_not_ge
  intro hn
  have hw : ∀ u, t + 1 ≤ u → u ≤ T + 1 →
      u - (t + 1) ≤ (s.outChan e).count u - (s.outChan e).count t +
        (s.outChan e).stalls t u := by
    intro u hu hT
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases hbase : u = t
      · omega
      · have hp := ih (by omega) (by omega)
        have hinput := (s.inChan e).count_mono (show t + 1 ≤ u by omega)
        have houtput := (s.outChan e).count_mono (show u ≤ T + 1 by omega)
        have hcount := q.count_eq u
        have hv := q.pending u (by
          intro hempty
          simp [hempty] at hcount
          omega)
        have hout := (s.outChan e).count_mono (show t ≤ u by omega)
        rw [Chan.stalls_succ _ (show t ≤ u by omega), Chan.count_succ]
        have hsignal : (if (s.outChan e).fire u then 1 else 0) +
            (if (s.outChan e).stall u then 1 else 0) = 1 := by
          simp only [Chan.fire, Chan.stall, hv, Bool.true_and]
          bool_cases (s.outChan e).ready u
        omega
  have hwindow := hw (T + 1) (by omega) (by omega)
  have hmono := (s.outChan e).count_mono (show t ≤ T + 1 by omega)
  unfold Stage.occupancy at hd
  have := ht.2
  omega

end SmallBuffer

/-- The list-backed, registered FIFO. The head is the oldest word. The
    empty-stage latency is one cycle, and input ready depends on pre-edge space. -/
def QueueFifo (cap : Nat) (α : Type) : Stage (List α) α α where
  init := []
  fwd q _ d := (!q.isEmpty, q.head?.getD d)
  bwd q _ _ _ := decide (q.length < cap)
  next q v d r := (if r then q.tail else q) ++
    (if v && decide (q.length < cap) then [d] else [])

namespace QueueFifo

variable {α : Type} {cap : Nat}

theorem inFire (e : Env α) (t : Nat) : (QueueFifo cap α |>.inChan e).fire t =
    (e.inValid t && decide (((QueueFifo cap α).state e t).length < cap)) := rfl

theorem outFire (e : Env α) (t : Nat) : (QueueFifo cap α |>.outChan e).fire t =
    (!((QueueFifo cap α).state e t).isEmpty && e.outReady t) := rfl

theorem inStall (e : Env α) (t : Nat) : (QueueFifo cap α |>.inChan e).stall t =
    (e.inValid t && !decide (((QueueFifo cap α).state e t).length < cap)) := rfl

theorem outStall (e : Env α) (t : Nat) : (QueueFifo cap α |>.outChan e).stall t =
    (!((QueueFifo cap α).state e t).isEmpty && !e.outReady t) := rfl

theorem next (e : Env α) (t : Nat) : (QueueFifo cap α).state e (t + 1) =
    (if e.outReady t then ((QueueFifo cap α).state e t).tail else (QueueFifo cap α).state e t) ++
    (if (QueueFifo cap α |>.inChan e).fire t then [e.inData t] else []) := rfl

theorem length_le (e : Env α) (t : Nat) : ((QueueFifo cap α).state e t).length ≤ cap := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [next, inFire]
    cases hv : e.inValid t <;> cases hr : e.outReady t <;>
      by_cases h : ((QueueFifo cap α).state e t).length < cap <;>
      simp [h, List.length_tail] <;> omega

def run (hc : 0 < cap) (e : Env α) :
    SmallBuffer.Run (QueueFifo cap α) e cap (max 1 (cap - 1)) where
  queue := (QueueFifo cap α).state e
  empty := rfl
  step t := by
    rw [next, outFire, inFire]
    change (QueueFifo cap α).state e t ++ _ =
      (if !((QueueFifo cap α).state e t).isEmpty && e.outReady t then
        [((QueueFifo cap α).state e t).head?.getD (e.inData t)] else []) ++ _
    cases hq : (QueueFifo cap α).state e t <;> cases hr : e.outReady t <;>
      simp [Stage.inChan]
  capacity := length_le e
  pending t h := by
    change !((QueueFifo cap α).state e t).isEmpty = true
    cases hq : (QueueFifo cap α).state e t <;> simp_all
  latency t hf := by
    rw [inFire] at hf
    rw [outFire, outStall]
    have hl : ((QueueFifo cap α).state e t).length < cap := by
      simpa using (Bool.and_eq_true_iff.mp hf).2
    cases hq : (QueueFifo cap α).state e t <;> cases hr : e.outReady t <;>
      simp_all <;> omega
  accept t hi ho := by
    rw [inStall] at hi
    rw [outStall] at ho
    have hfull : cap ≤ ((QueueFifo cap α).state e t).length := by
      simpa using (Bool.and_eq_true_iff.mp hi).2
    have hq : (QueueFifo cap α).state e t ≠ [] := by
      intro h
      simp [h] at hfull
      omega
    have hr : e.outReady t = true := by
      cases hs : (QueueFifo cap α).state e t <;> simp_all
    have hfire : ((QueueFifo cap α).inChan e).fire t = false := by
      simp [inFire, Nat.not_lt.mpr hfull]
    change decide (((QueueFifo cap α).state e (t + 1)).length < cap) = true
    have hb := length_le (cap := cap) e t
    rw [next, hr, hfire]
    simp [List.length_tail]
    omega

theorem outStable : (QueueFifo cap α).OutStable := by
  intro e _ t hs
  rw [outStall] at hs
  have hr := (Bool.and_eq_true_iff.mp hs).2
  change (!((QueueFifo cap α).state e (t + 1)).isEmpty = true) ∧
    ((QueueFifo cap α).state e (t + 1)).head?.getD (e.inData (t + 1)) =
      ((QueueFifo cap α).state e t).head?.getD (e.inData t)
  rw [next]
  cases hq : (QueueFifo cap α).state e t <;> simp_all

theorem stallBound (hc : 1 < cap) : (QueueFifo cap α).StallBound 1 := by
  apply SmallBuffer.stall_of_potential (fun e t =>
    if ((QueueFifo cap α).state e t).length = cap then 1 else 0)
  · intro e _ t
    split <;> omega
  · intro e _ t
    have hb := length_le (cap := cap) e t
    rw [inStall, outStall, next, inFire]
    cases hq : (QueueFifo cap α).state e t with
    | nil =>
      have hn' : 1 ≠ cap := by omega
      cases hv : e.inValid t <;> cases hr : e.outReady t <;>
        simp [hn', show 0 < cap by omega]
    | cons x xs =>
      have hb' : xs.length + 1 ≤ cap := by simpa [hq] using hb
      by_cases h : xs.length + 1 < cap <;>
        cases hv : e.inValid t <;> cases hr : e.outReady t <;>
        simp [h] <;> split <;> (try split) <;> omega

theorem streamContract (hc : 1 < cap) (hα : Nonempty α) :
    StreamContract (QueueFifo cap α) id cap (max 1 (cap - 1)) 1 1 := by
  have h := fun (e : Env α) (_ : (QueueFifo cap α).Admissible e) => run (by omega : 0 < cap) e
  have hl := SmallBuffer.latency h
  have ha := SmallBuffer.accept h
  exact ⟨SmallBuffer.refines h, SmallBuffer.capacity h, outStable, hl, ha,
    stallBound hc, nonVacuousOfBounds _ _ _ _ _ _ hα hl ha⟩

theorem queued (hc : 1 < cap) (d : α) : (QueueFifo cap α).NonVacuousQueued := by
  let e : Env α := ⟨fun _ => true, fun _ => d, fun _ => true⟩
  have he : (QueueFifo cap α).Admissible e := fun _ _ => ⟨rfl, rfl⟩
  have h0 : 0 < cap := by omega
  have hq1 : (QueueFifo cap α).state e 1 = [d] := by simp [QueueFifo, Stage.state, e, h0]
  have hq2 : (QueueFifo cap α).state e 2 = [d] := by
    rw [next, inFire, hq1]
    simp [e, hc]
  have hi0 : ((QueueFifo cap α).inChan e).fire 0 = true := by
    change (true && decide (0 < cap)) = true
    simp [h0]
  have hi1 : ((QueueFifo cap α).inChan e).fire 1 = true := by simp [inFire, hq1, e, hc]
  have ho0 : ((QueueFifo cap α).outChan e).fire 0 = false := rfl
  have ho1 : ((QueueFifo cap α).outChan e).fire 1 = true := by simp [outFire, hq1, e]
  have ho2 : ((QueueFifo cap α).outChan e).fire 2 = true := by simp [outFire, hq2, e]
  refine ⟨e, he, 1, 1, 2, ⟨hi1, ?_⟩, ?_, ⟨ho2, ?_⟩⟩
  · simp [Chan.count, hi0]
  · simp [Stage.occupancy, Chan.count, hi0, ho0]
  · simp [Chan.count, ho0, ho1]

theorem occupancyContract (hc : 1 < cap) (hα : Nonempty α) :
    OccupancyContract (QueueFifo cap α) cap 1 := by
  have hpos : 0 < cap := by omega
  have h := fun (e : Env α) (_ : (QueueFifo cap α).Admissible e) => run hpos e
  obtain ⟨d⟩ := hα
  exact ⟨SmallBuffer.capacity h, SmallBuffer.latencyOccupancy h,
    (streamContract hc ⟨d⟩).nonVacuous, queued hc d⟩

/-- A one-slot non-fall-through FIFO accepts only while empty, so it cannot
    witness a transfer entering behind an already queued word. -/
theorem not_queued_one : ¬ (QueueFifo 1 α).NonVacuousQueued := by
  intro h
  obtain ⟨e, _, k, t, _, ht, ho, _⟩ := h
  have hi := ht.1
  rw [inFire] at hi
  have hl : ((QueueFifo 1 α).state e t).length < 1 := by
    simpa using (Bool.and_eq_true_iff.mp hi).2
  have hc := (run (by decide : 0 < 1) e).count_eq t
  change (QueueFifo 1 α |>.inChan e).count t = (QueueFifo 1 α |>.outChan e).count t +
    ((QueueFifo 1 α).state e t).length at hc
  unfold Stage.occupancy at ho
  omega

theorem not_stallBound_one : ¬ (QueueFifo 1 Nat).StallBound 1 := by
  intro h
  let e : Env Nat := ⟨fun _ => true, fun _ => 0, fun _ => true⟩
  have he : (QueueFifo 1 Nat).Admissible e := fun _ _ => ⟨rfl, rfl⟩
  have hi : ((QueueFifo 1 Nat).inChan e).stalls 0 4 = 2 := by decide
  have ho : ((QueueFifo 1 Nat).outChan e).stalls 0 4 = 0 := by decide
  have hc := h e he 0 4
  omega

#print axioms occupancyToLatency
#print axioms Stage.occupancyContract_of_obsEquiv
#print axioms SmallBuffer.latencyOccupancy
#print axioms QueueFifo.inFire
#print axioms QueueFifo.outFire
#print axioms QueueFifo.inStall
#print axioms QueueFifo.outStall
#print axioms QueueFifo.next
#print axioms QueueFifo.length_le
#print axioms QueueFifo.outStable
#print axioms QueueFifo.stallBound
#print axioms QueueFifo.streamContract
#print axioms QueueFifo.queued
#print axioms QueueFifo.occupancyContract
#print axioms QueueFifo.not_queued_one
#print axioms QueueFifo.not_stallBound_one

end QueueFifo
end StreamLib
