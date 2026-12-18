/-
W-001 Experiment 4: occupancy-aware FIFO latency (`StreamLib/Spec/FifoOccupancy.lean`). Appended to `Sim.lean` by
`run.sh`. Scratch, not part of the library.

  1. Proof of `OccupancyToLatencyStatement` (the plain bound follows from the occupancy-aware one plus capacity).
  2. Proof that `LatencyBound L` implies `LatencyOccupancyBound L` (the new statement is never weaker per constant).
  3. Bounded sweeps on the R-001 shift-register FIFO model `srlFifo n` (axis_srl_fifo): the smallest `L0` is the
     same for every depth, while the smallest plain `L` grows with the depth.
  4. `NonVacuousQueued` witness for `srlFifo 2`.
-/

open StreamLib

namespace W001.Exp4

/-! ### 1-2. Proofs -/

theorem occupancyToLatency : OccupancyToLatencyStatement := by
  intro σ α β s L0 n hocc hcap e he k tIn htr T hT
  apply hocc e he k tIn htr T
  have hc := hcap e he (tIn + 1)
  have hin : (s.inChan e).count (tIn + 1) = k + 1 := by
    simp [Chan.count, htr.1, htr.2]
  have hout : (s.outChan e).count (tIn + 1) ≤ (s.outChan e).count tIn + 1 := by
    simp only [Chan.count]
    split <;> omega
  unfold Stage.occupancy
  rw [htr.2]
  omega

theorem latency_imp_occupancy {σ α β : Type} (s : Stage σ α β) (L : Nat) :
    s.LatencyBound L → s.LatencyOccupancyBound L := by
  intro h e he k tIn htr T hT
  exact h e he k tIn htr T (by omega)

/-! ### 3. Sweeps on `srlFifo n` -/

/-- R-001's model of `axis_srl_fifo` (`DEPTH = depth`): output is the head of the queue, ready is "not full". -/
def srlFifo (depth : Nat) {α : Type} : Stage (List α) α α where
  init := []
  fwd q _ d0 := match q with | [] => (false, d0) | x :: _ => (true, x)
  bwd q _ _ _ := q.length < depth
  next q inV inD outR :=
    let inR := q.length < depth
    let outV := !q.isEmpty
    let popped := if outR && outV then q.tail else q
    if inV && inR then popped ++ [inD] else popped

open W001.Sim in
def report (depth H : Nat) : String :=
  let s := srlFifo depth (α := Nat)
  let l0 := sweepMax s H fun r => minLatOcc (counts r)
  let l := sweepMax s H fun r => minLat (counts r)
  s!"srlFifo {depth}, horizon {H}: min L0 (occupancy-aware) = {l0}, min L (plain) = {l}"

#eval report 1 8
#eval report 2 8
#eval report 3 8
#eval report 4 8
#eval report 5 8

/-! ### 4. Non-vacuity witness

Upstream always offers item 0; downstream is ready only from cycle 2 on. Item 0 enters at cycle 0, item 1 enters at
cycle 1 while item 0 is still inside (occupancy 1), and item 1 leaves at cycle 3. -/

def witnessEnv : Env Nat :=
  { inValid := fun _ => true, inData := fun _ => 0, outReady := fun t => decide (2 ≤ t) }

theorem srlFifo2_nonVacuousQueued : (srlFifo 2 (α := Nat)).NonVacuousQueued := by
  refine ⟨witnessEnv, ?_, 1, 1, 3, ?_, ?_, ?_⟩
  · intro t _
    exact ⟨rfl, rfl⟩
  · exact ⟨by decide, by decide⟩
  · decide
  · exact ⟨by decide, by decide⟩


#print axioms occupancyToLatency
#print axioms latency_imp_occupancy
#print axioms srlFifo2_nonVacuousQueued

end W001.Exp4
