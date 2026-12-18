/-
Spec v3, signed off at gate G2 on 2026-12-18 (orchestration/DECISIONS/ADR-002-G2-spec-signoff.md). Locked by
`spec.lock`: statements change only through an ADR the student approves.
v2 applied adversarial review R-001 (orchestration/reviews/R-001.md): F-1 stall-window off-by-one, F-2 latency
composition, F-3 fairness, F-4 vacuity and type generality, F-5/F-7 notes. v3 applies the academic reviews R-002 and
R-003: `SeqLatencyGeneralStatement` was false in v2 (counterexample in
`orchestration/reviews/R-003/Exp1_SeqGeneralRefuted.lean`) and now assumes `NoSpurious`; closure statements make the
`StreamContract` bundle compose.

Contract families for single-input, single-output stages. Every contract is a `Prop` about a stage; parameterized
blocks (a FIFO of depth `n`, a pipeline of `k` stages) state them once for all parameter values. Proofs live in
`StreamLib/Proofs/`; statements here are locked by `spec.lock` after sign-off.

Every contract assumes only that the upstream source obeys the AXI-Stream rule (`Chan.SourceStable`) on the input
channel. Downstream `ready` is arbitrary: that is the backpressure.

The timing contracts here are the 1:1 contracts: output transfer `k` corresponds to input transfer `k`. They count
transfer indices, not data, so they mean "item `k`" only together with `Refines` (hence the `StreamContract` bundle).
Width converters and parsers use the beat-mapped contracts in `BeatMap.lean`; arbiters, credit links and the
occupancy-aware FIFO bound are in `Arbiter.lean`, `Credit.lean` and `FifoOccupancy.lean`.
-/
import StreamLib.Spec.Stage

namespace StreamLib

namespace Stage

variable {σ α β : Type}

/-- The upstream source obeys the AXI-Stream rule in this run. -/
def Admissible (s : Stage σ α β) (e : Env α) : Prop := (s.inChan e).SourceStable

/-- Safety: whatever leaves is, in order, a prefix of `F` applied to what entered.
For buffers `F = id`: no drop, no duplication, no reordering. -/
def Refines (s : Stage σ α β) (F : List α → List β) : Prop :=
  ∀ e, s.Admissible e → ∀ t, (s.outChan e).transfers t <+: F ((s.inChan e).transfers t)

/-- Capacity: at most `n` items are inside the stage at any time. -/
def Capacity (s : Stage σ α β) (n : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ t, (s.inChan e).count t ≤ (s.outChan e).count t + n

/-- The stage's own output obeys the AXI-Stream source rule, so it can feed another stage. -/
def OutStable (s : Stage σ α β) : Prop :=
  ∀ e, s.Admissible e → (s.outChan e).SourceStable

/-- Stall-relative latency bound.
If transfer `k` enters at cycle `tIn`, then by any cycle `T` with `T ≥ tIn + L + (output stalls in [tIn, T])`,
transfer `k` has left (it fired at some cycle `≤ T`). Downstream stalls extend the deadline one-for-one; nothing else
may. If downstream stalls forever the hypothesis never holds, so the bound is meaningful under arbitrary
backpressure. The stall window is closed at `T` (R-001 F-1: a half-open window wrongly charged a stall at cycle `T`
against the block). `L` is a function of the block's parameters; for a FIFO it grows with depth, because items queued
before `tIn` must leave first (R-001 F-5). -/
def LatencyBound (s : Stage σ α β) (L : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ k tIn, (s.inChan e).TransferAt k tIn →
    ∀ T, tIn + L + (s.outChan e).stalls tIn (T + 1) ≤ T → k < (s.outChan e).count (T + 1)

/-- Stall-relative acceptance bound: if upstream offers data at cycle `t`, it is accepted by any cycle `T` with
`T ≥ t + A + (output stalls in [t, T])`. Rules out a stage that stops accepting input while downstream is ready. -/
def AcceptBound (s : Stage σ α β) (A : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ t, e.inValid t = true →
    ∀ T, t + A + (s.outChan e).stalls t (T + 1) ≤ T → (s.inChan e).count t < (s.inChan e).count (T + 1)

/-- Cumulative stall bound (R-001 F-2): over any window, the stage stalls its upstream at most `B` cycles more than
its downstream stalls it. Holds with small constant `B` for wires, skid buffers and FIFOs; fails for every `B` for a
bubble-inserting register (`axis_register` REG_TYPE=1), which is exactly what breaks linear latency composition. -/
def StallBound (s : Stage σ α β) (B : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ a b, (s.inChan e).stalls a b ≤ B + (s.outChan e).stalls a b

/-- Fairness-conditioned absolute latency bound: if downstream never stalls for `r` consecutive cycles, transfer `k`
leaves within `G` cycles of entering. `LatencyBound L` gives this with `G = L * r + r - 1` (R-002, R-003: a window of
`n` cycles with no `r` consecutive stalls has at least `n / r` non-stall cycles). -/
def FairLatencyBound (s : Stage σ α β) (r G : Nat) : Prop :=
  ∀ e, s.Admissible e → (s.outChan e).NoLongStall r → ∀ k tIn, (s.inChan e).TransferAt k tIn →
    ∃ tOut, tOut ≤ tIn + G ∧ (s.outChan e).TransferAt k tOut

/-- Non-vacuity (R-001 F-4): some admissible run moves data through the stage. Without this, a stage that never
accepts satisfies `Refines`, `Capacity 0`, `OutStable` and `LatencyBound L` for every `L`. -/
def NonVacuous (s : Stage σ α β) : Prop :=
  ∃ e, s.Admissible e ∧ ∃ tIn tOut, (s.inChan e).TransferAt 0 tIn ∧ (s.outChan e).TransferAt 0 tOut

/-- No spurious output (v3): the stage never delivers more items than it has accepted. Implied by `Refines F` whenever
`F` never lengthens its input, in particular `F = id` and `F = List.map f` (`RefinesNoSpuriousStatement`). Without
it, `SeqLatencyGeneralStatement` is false (R-002, R-003). -/
def NoSpurious (s : Stage σ α β) : Prop :=
  ∀ e, s.Admissible e → ∀ t, (s.outChan e).count t ≤ (s.inChan e).count t

end Stage

/-- The full contract a streaming buffer stage is proved against (R-001 F-4: contracts are only meaningful together;
`AcceptBound` and `NonVacuous` rule out stages that satisfy the others by never moving data). -/
structure StreamContract {σ α β : Type} (s : Stage σ α β) (F : List α → List β)
    (C L A B : Nat) : Prop where
  refines    : s.Refines F
  capacity   : s.Capacity C
  outStable  : s.OutStable
  latency    : s.LatencyBound L
  accept     : s.AcceptBound A
  stall      : s.StallBound B
  nonVacuous : s.NonVacuous

/-- `G` respects the prefix order, so composing refinements stays sound. -/
def PrefixMono {β γ : Type} (G : List β → List γ) : Prop :=
  ∀ l₁ l₂, l₁ <+: l₂ → G l₁ <+: G l₂

/-! ### Composition statements (proof targets in `StreamLib/Proofs/`)

These are the library's composition theorems, stated as `Prop`s so the statements can be locked separately from the
proofs. The latency forms come from review R-001 F-2, which proved that `La + Lb` and `La + Lb + Cb` are both false
(counterexamples in `orchestration/reviews/R-001/Exp2_LatencyComposition.lean`). They are candidates: if a proof
attempt finds them false, the statement is revised with an ADR.

The headline composition theorem (ADR-002) is `SeqLatencyStallStatement`: stages with a cumulative stall bound
compose with latency linear in the number of stages. `SeqLatencyGeneralStatement` is the fallback for stages that
insert bubbles; applied repeatedly it grows quadratically. -/

/-- Safety composes: `a ⨾ b` refines `G ∘ F`. -/
def SeqRefinesStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ) (F : List α → List β) (G : List β → List γ),
    a.Refines F → b.Refines G → a.OutStable → PrefixMono G → (a.seq b).Refines (G ∘ F)

/-- General latency composition, valid even when `b` inserts bubbles: the internal channel can stall at most
`Ab` extra cycles per item queued in `a`. v3 adds `a.NoSpurious`: a stage that emits beats it never received creates
stall bursts that `Capacity` does not count, and the v2 statement was false (R-002, R-003). -/
def SeqLatencyGeneralStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ) (Ca La Aa Lb Ab : Nat),
    a.NoSpurious → a.Capacity Ca → a.OutStable → a.LatencyBound La → a.AcceptBound Aa →
    b.LatencyBound Lb → b.AcceptBound Ab →
    (a.seq b).LatencyBound (La + Lb + Ca * Ab) ∧ (a.seq b).AcceptBound (Aa + (Ca + 1) * Ab)

/-- Headline theorem (ADR-002). Linear latency composition for stages with a cumulative stall bound (skid buffers,
FIFOs): `k` such stages compose with latency linear in `k`. Needs no `NoSpurious` hypothesis: `b`'s `StallBound`
bounds every stall on the internal channel, spurious beats included (R-003 section 1.3). -/
def SeqLatencyStallStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ) (La Aa Ba Lb Bb : Nat),
    a.OutStable → a.LatencyBound La → a.AcceptBound Aa → b.LatencyBound Lb → b.StallBound Bb →
    (a.seq b).LatencyBound (La + Lb + Bb) ∧ (a.seq b).AcceptBound (Aa + Bb) ∧
    (a.StallBound Ba → (a.seq b).StallBound (Ba + Bb))

/-- A refinement whose specification never lengthens its input gives `NoSpurious`. -/
def RefinesNoSpuriousStatement : Prop :=
  ∀ (σ α β : Type) (s : Stage σ α β) (F : List α → List β),
    (∀ l, (F l).length ≤ l.length) → s.Refines F → s.NoSpurious

/-- Capacity composes by addition. -/
def SeqCapacityStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ) (Ca Cb : Nat),
    a.OutStable → a.Capacity Ca → b.Capacity Cb → (a.seq b).Capacity (Ca + Cb)

/-- The AXI source rule is preserved by composition. -/
def SeqOutStableStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ),
    a.OutStable → b.OutStable → (a.seq b).OutStable

/-- `NonVacuous` follows from the two progress contracts when there is a data value to send: offer it every cycle to
an always-ready sink. So non-vacuity of a composite needs no separate argument. -/
def NonVacuousOfBoundsStatement : Prop :=
  ∀ (σ α β : Type) (s : Stage σ α β) (L A : Nat), Nonempty α → s.LatencyBound L → s.AcceptBound A → s.NonVacuous

/-- The full bundle composes, using the linear stall-based latency composition. -/
def SeqContractStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ) (F : List α → List β) (G : List β → List γ)
    (Ca La Aa Ba Cb Lb Ab Bb : Nat),
    Nonempty α → PrefixMono G → StreamContract a F Ca La Aa Ba → StreamContract b G Cb Lb Ab Bb →
    StreamContract (a.seq b) (G ∘ F) (Ca + Cb) (La + Lb + Bb) (Aa + Bb) (Ba + Bb)

end StreamLib
