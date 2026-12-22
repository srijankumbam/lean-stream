import StreamLib.Blocks.AxisFifo
import StreamLib.Proofs.Fifo.Trace

namespace StreamLib.AxisFifo

/-- A continuously offered word and an always-ready sink expose the three
    edges from write, through pipe0, through pipe1, to the output. -/
theorem not_latencyOccupancy_two :
    ¬ (afterReset 8 4 (fun _ => 0) 0 0).LatencyOccupancyBound 2 := by
  intro h
  let e : Env (BitVec 9) := ⟨fun _ => true, fun _ => 0, fun _ => true⟩
  have he : (afterReset 8 4 (fun _ => 0) 0 0).Admissible e :=
    fun _ _ => ⟨rfl, rfl⟩
  have ht : ((afterReset 8 4 (fun _ => 0) 0 0).inChan e).TransferAt 0 0 :=
    ⟨by decide, rfl⟩
  have hd : 0 + 2 + (afterReset 8 4 (fun _ => 0) 0 0).occupancy e 0 +
      ((afterReset 8 4 (fun _ => 0) 0 0).outChan e).stalls 0 (2 + 1) ≤ 2 := by decide
  have hn : ((afterReset 8 4 (fun _ => 0) 0 0).outChan e).count (2 + 1) = 0 := by decide
  have := h e he 0 0 ht 2 hd
  omega

theorem not_occupancyContract_two :
    ¬ OccupancyContract (afterReset 8 4 (fun _ => 0) 0 0) (capacity 4 + 2) 2 := by
  intro h
  exact not_latencyOccupancy_two h.latencyOcc

/-- The empty-latency obstruction is independent of retained payloads. -/
theorem not_latencyOccupancy_two_seeded (w depth : Nat) (mem : Nat → BitVec (w + 1))
    (p0 p1 : BitVec (w + 1)) : ¬ (afterReset w depth mem p0 p1).LatencyOccupancyBound 2 := by
  intro h
  let s := afterReset w depth mem p0 p1
  let e : Env (BitVec (w + 1)) := ⟨fun _ => true, fun _ => 0, fun _ => true⟩
  have he : s.Admissible e := fun _ _ => ⟨rfl, rfl⟩
  have hc : capacity depth < 2 ^ (addrWidth depth + 1) := by
    rw [Nat.pow_succ]
    have hp : 0 < capacity depth := Nat.two_pow_pos _
    unfold capacity at hp ⊢
    omega
  have hne : (BitVec.ofNat (addrWidth depth + 1) (capacity depth)) ≠ 0 := by
    rw [Ne, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    change capacity depth ≠ 0
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  have hf : (s.inChan e).fire 0 = true := by
    simp [s, e, Stage.inChan, Stage.state, Chan.fire, afterReset, stage, full]
    exact Ne.symm hne
  have ht : (s.inChan e).TransferAt 0 0 := ⟨hf, rfl⟩
  have hd : 0 + 2 + s.occupancy e 0 + (s.outChan e).stalls 0 (2 + 1) ≤ 2 := by
    simp [Stage.occupancy, Chan.stalls, Chan.stallCount, Chan.stall, Stage.outChan, e, Chan.count]
  have hn : (s.outChan e).count (2 + 1) = 0 := by
    simp [s, e, Chan.count, Chan.fire, Stage.outChan, Stage.state, afterReset, stage, nextState]
  have h' : s.LatencyOccupancyBound 2 := h
  have := h' e he 0 0 ht 2 hd
  omega

/-- Consequently the requested simulation from any abstract FIFO satisfying
    the planned occupancy contract is impossible, even on valid-only traces. -/
theorem no_validObsEquiv_occupancy_two {σ : Type} (w depth : Nat)
    (mem : Nat → BitVec (w + 1)) (p0 p1 : BitVec (w + 1))
    (q : Stage σ (BitVec (w + 1)) (BitVec (w + 1))) (C : Nat)
    (hc : OccupancyContract q C 2) : ¬ q.ValidObsEquiv (afterReset w depth mem p0 p1) := by
  intro h
  exact not_latencyOccupancy_two_seeded w depth mem p0 p1
    (Stage.occupancyContract_of_validObsEquiv h hc).latencyOcc

#print axioms not_latencyOccupancy_two
#print axioms not_occupancyContract_two
#print axioms not_latencyOccupancy_two_seeded
#print axioms no_validObsEquiv_occupancy_two

end StreamLib.AxisFifo
