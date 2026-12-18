/-
Spec v3, signed off at gate G2 on 2026-12-18 (orchestration/DECISIONS/ADR-002-G2-spec-signoff.md). Locked by
`spec.lock`: statements change only through an ADR the student approves.
Spec extension W-001 (4 of 4): occupancy-aware latency, from review R-001 F-5.

`LatencyBound s L` must charge an item for everything that could be queued ahead of it, so for a FIFO of depth `n` the
constant `L` grows with `n` (an adversary stalls the output before `tIn` to fill the FIFO, then releases it). That is
true but not sharp. The statement here measures the queue instead: an item that finds `o` items already inside the
stage when it enters leaves within `L0 + o` cycles plus downstream stalls, where `L0` is the latency through an empty
stage and does not depend on the depth. Together with `Capacity s n` it gives back `LatencyBound s (L0 + n)`.

This file adds definitions only. It does not change `Chan.lean`, `Stage.lean` or `Contracts.lean`.
-/
import StreamLib.Spec.Contracts

namespace StreamLib

namespace Stage

variable {σ α β : Type}

/-- Items inside the stage at the start of cycle `t`: accepted so far minus delivered so far. For a buffer that
refines the identity this is the number of items queued ahead of an item that enters at cycle `t`. -/
def occupancy (s : Stage σ α β) (e : Env α) (t : Nat) : Nat :=
  (s.inChan e).count t - (s.outChan e).count t

/-- Occupancy-aware, stall-relative latency bound.
If transfer `k` enters at cycle `tIn` and finds `occupancy e tIn` items already inside, then by any cycle `T` with
`T ≥ tIn + L0 + occupancy + (output stalls in [tIn, T])`, transfer `k` has left. `L0` is the empty-stage latency: for a
FIFO it is a small constant independent of the depth. Each queued item ahead may cost one cycle, each downstream stall
one more cycle, and nothing else may delay the item. Same closed stall window as `LatencyBound` (R-001 F-1). -/
def LatencyOccupancyBound (s : Stage σ α β) (L0 : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ k tIn, (s.inChan e).TransferAt k tIn →
    ∀ T, tIn + L0 + s.occupancy e tIn + (s.outChan e).stalls tIn (T + 1) ≤ T → k < (s.outChan e).count (T + 1)

/-- Non-vacuity for the occupancy statement: some admissible run has an item that enters while another item is
still inside (`0 < occupancy`) and later leaves. This rules out stages that never queue, for which the occupancy term
is always zero and the statement says nothing beyond `LatencyBound`. -/
def NonVacuousQueued (s : Stage σ α β) : Prop :=
  ∃ e, s.Admissible e ∧ ∃ k tIn tOut,
    (s.inChan e).TransferAt k tIn ∧ 0 < s.occupancy e tIn ∧ (s.outChan e).TransferAt k tOut

end Stage

/-- The occupancy-aware contract for a FIFO-like buffer: the sharp latency statement, together with the capacity
that bounds the occupancy and both non-vacuity witnesses. Intended use: `fifo n` satisfies it with `L0` independent
of `n`, while its `StreamContract` carries a latency constant that grows with `n`. -/
structure OccupancyContract {σ α β : Type} (s : Stage σ α β) (C L0 : Nat) : Prop where
  capacity   : s.Capacity C
  latencyOcc : s.LatencyOccupancyBound L0
  nonVacuous : s.NonVacuous
  queued     : s.NonVacuousQueued

/-- The plain bound follows from the occupancy-aware one: occupancy at `tIn` is at most the capacity `n`, so
`LatencyOccupancyBound s L0` and `Capacity s n` give `LatencyBound s (L0 + n)`. (Proof target; a proof sketch is
checked in `orchestration/reviews/W-001/`.) -/
def OccupancyToLatencyStatement : Prop :=
  ∀ (σ α β : Type) (s : Stage σ α β) (L0 n : Nat),
    s.LatencyOccupancyBound L0 → s.Capacity n → s.LatencyBound (L0 + n)

end StreamLib
