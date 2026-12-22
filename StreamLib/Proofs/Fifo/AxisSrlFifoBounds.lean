import StreamLib.Proofs.Fifo.Abstract
import StreamLib.Blocks.AxisSrlFifo

namespace StreamLib.AxisSrlFifo

/-- At depth one, an acceptance with ready high while empty increments the
    count but leaves full low. A second acceptance with ready low then exceeds
    the nominal capacity. -/
theorem not_capacity_one : ¬ (afterReset 8 1 [0]).Capacity 1 := by
  intro h
  let e : Env (BitVec 9) := ⟨fun _ => true, fun _ => 0, fun t => decide (t = 0)⟩
  have he : (afterReset 8 1 [0]).Admissible e := fun _ _ => ⟨rfl, rfl⟩
  have hi : ((afterReset 8 1 [0]).inChan e).count 2 = 2 := by decide
  have ho : ((afterReset 8 1 [0]).outChan e).count 2 = 0 := by decide
  have hc := h e he 2
  omega

/-- The raw channel record also contains invalid output data. With a zero
    retained memory and a nonzero offered word, this differs at cycle zero. -/
theorem not_rawObsEquiv : ¬ (QueueFifo 2 (BitVec 9)).ObsEquiv (afterReset 8 2 [0, 0]) := by
  intro h
  let e : Env (BitVec 9) := ⟨fun _ => true, fun _ => 1, fun _ => true⟩
  have hd := congrArg (fun c : Chan (BitVec 9) => c.data 0) (h e).2
  have hn : ((QueueFifo 2 (BitVec 9)).outChan e).data 0 = 1 := rfl
  have hz : ((afterReset 8 2 [0, 0]).outChan e).data 0 = 0 := by decide
  rw [hn, hz] at hd
  contradiction

#print axioms not_capacity_one
#print axioms not_rawObsEquiv

end StreamLib.AxisSrlFifo
