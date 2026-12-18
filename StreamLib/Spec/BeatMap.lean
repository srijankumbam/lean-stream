/-
Spec v3, signed off at gate G2 on 2026-12-18 (orchestration/DECISIONS/ADR-002-G2-spec-signoff.md). Locked by
`spec.lock`: statements change only through an ADR the student approves.
Spec extension W-001 (1 of 4): timing contracts for stages that do not map one input beat to one output beat.

Examples: `axis_adapter` upsizing 8 to 32 bits (four input bytes, or fewer at `tlast`, make one output word),
downsizing 32 to 8 bits (one input word makes up to four output bytes, fewer when `tkeep` marks bytes empty), and the
ITCH `parser_top` (a whole message of input bytes makes one book command, and some messages make none).

The mapping between beats is a property of the data, not of the timing: whether byte 3 ends a word depends on
`tlast`. So the beat mapping is a function `N : List α → Nat` giving the number of output beats that are fully
determined once the input prefix `xs` has been accepted. For a stage that refines `F`, the natural choice is
`N xs = (F xs).length`. In the 1:1 case `N = List.length`, and every definition below reduces to its counterpart in
`Contracts.lean` (statement `BeatMapReducesStatement`; checked in `orchestration/reviews/W-001/`).

Index form, for readers who prefer it: output transfer `j` depends on input transfers `0 .. g j`, where `g j` is the
least `m` with `j < N (first m + 1 input beats)`. The input transfer that completes output beat `j` is input transfer
`g j`; `Chan.CompletesAt` below names the cycle at which it happens.

Only the latency, capacity and non-vacuity contracts need a beat map. `Refines`, `OutStable` and `AcceptBound` in
`Contracts.lean` never relate input and output indices, so they apply unchanged. `StallBound` is deliberately left out
of the bundle: a 32-to-8 downsizer stalls its input three cycles in four with no downstream stall, so it fails
`StallBound` for every `B` (a rate-aware stall bound is an open question below).

This file adds definitions only. It does not change `Chan.lean`, `Stage.lean` or `Contracts.lean`.
-/
import StreamLib.Spec.Contracts

namespace StreamLib

/-- A beat map: `N xs` is the number of output beats fully determined by the input prefix `xs`. -/
abbrev BeatMap (α : Type) : Type := List α → Nat

namespace BeatMap

variable {α β : Type}

/-- More input never determines fewer output beats. Every beat map used in a contract must satisfy this. -/
def Mono (N : BeatMap α) : Prop := ∀ l₁ l₂, l₁ <+: l₂ → N l₁ ≤ N l₂

/-- The 1:1 beat map: input beat `k` determines output beat `k`. -/
def oneToOne : BeatMap α := List.length

/-- The beat map induced by a functional specification `F`: output beat `j` is due once `F` of the input so far has
more than `j` elements. -/
def ofSpec (F : List α → List β) : BeatMap α := fun xs => (F xs).length

end BeatMap

namespace Chan

variable {α : Type}

/-- The input transfer at cycle `tIn` completes the input needed for output beat `j`: before it, fewer than `j + 1`
output beats were determined; after it, more than `j` are. In the 1:1 case this is `TransferAt j tIn`. -/
def CompletesAt (c : Chan α) (N : BeatMap α) (j tIn : Nat) : Prop :=
  c.fire tIn = true ∧ N (c.transfers tIn) ≤ j ∧ j < N (c.transfers (tIn + 1))

end Chan

namespace Stage

variable {σ α β : Type}

/-- Capacity measured in output beats: at most `n` output beats are determined by accepted input but not yet
delivered. Partial words (an upsizer holding three of four bytes) are not counted, since they determine no output
beat yet. With `N = List.length` this is `Capacity`. -/
def CapacityMap (s : Stage σ α β) (N : BeatMap α) (n : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ t, N ((s.inChan e).transfers t) ≤ (s.outChan e).count t + n

/-- Stall-relative latency bound with a beat map.
If the input transfer at cycle `tIn` completes output beat `j`, then by any cycle `T` with
`T ≥ tIn + L + (output stalls in [tIn, T])`, output beat `j` has left. For a downsizer one input word completes
several output beats at once, so `L` includes the time to send them one per cycle (the width ratio). With
`N = List.length` this is `LatencyBound`. -/
def LatencyBoundMap (s : Stage σ α β) (N : BeatMap α) (L : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ j tIn, (s.inChan e).CompletesAt N j tIn →
    ∀ T, tIn + L + (s.outChan e).stalls tIn (T + 1) ≤ T → j < (s.outChan e).count (T + 1)

/-- Non-vacuity with a beat map: some admissible run completes output beat 0 and delivers it. With
`N = List.length` this is `NonVacuous`. -/
def NonVacuousMap (s : Stage σ α β) (N : BeatMap α) : Prop :=
  ∃ e, s.Admissible e ∧ ∃ tIn tOut, (s.inChan e).CompletesAt N 0 tIn ∧ (s.outChan e).TransferAt 0 tOut

end Stage

/-- The full contract for a beat-mapped stage (width converters, parsers). The beat map is the one induced by the
functional specification `F`, so the timing claims count exactly the output beats `F` promises. `StallBound` is not
included; see the module docstring. -/
structure BeatMapContract {σ α β : Type} (s : Stage σ α β) (F : List α → List β) (C L A : Nat) : Prop where
  specMono   : PrefixMono F
  refines    : s.Refines F
  capacity   : s.CapacityMap (BeatMap.ofSpec F) C
  outStable  : s.OutStable
  latency    : s.LatencyBoundMap (BeatMap.ofSpec F) L
  accept     : s.AcceptBound A
  nonVacuous : s.NonVacuousMap (BeatMap.ofSpec F)

/-- The 1:1 case reduces to the existing contracts: with `N = List.length`, `CapacityMap`, `LatencyBoundMap` and
`NonVacuousMap` are equivalent to `Capacity`, `LatencyBound` and `NonVacuous`. (Proof target; checked in
`orchestration/reviews/W-001/`.) -/
def BeatMapReducesStatement : Prop :=
  ∀ (σ α β : Type) (s : Stage σ α β) (n L : Nat),
    (s.CapacityMap BeatMap.oneToOne n ↔ s.Capacity n) ∧
    (s.LatencyBoundMap BeatMap.oneToOne L ↔ s.LatencyBound L) ∧
    (s.NonVacuousMap BeatMap.oneToOne ↔ s.NonVacuous)

/-- Composition of beat-mapped stages (ADR-002, answer (d): `parser_top` is `moldudp64_rx` then `itch_parser`). If `a`
refines `Fa` and `b` has beat map `Nb`, the composite's beat map is `Nb ∘ Fa`: an output beat of `b` is determined
once the input of `a` determines enough of `a`'s output. Same constants as the headline `SeqLatencyStallStatement`,
which this reduces to in the 1:1 case (`Fa` length-preserving, `Nb = List.length`).

Proof idea: if the input transfer at `tIn` completes composite beat `j`, the beat of `a`'s output whose transfer
completes `j` for `b` was itself completed by `a` at `tIn` (an earlier one would have completed `j` earlier). So `a`'s
`LatencyBoundMap` bounds when it reaches `b`, `b`'s `StallBound` bounds the stalls on the internal channel, and `b`'s
`LatencyBoundMap` finishes the chain. `Refines` and `PrefixMono Fa` identify the internal channel's data with `Fa`.
A candidate, like the other composition statements: revised by an ADR if a proof attempt finds it false. A `b`
without a constant stall bound (a downsizer) needs a rate-aware variant, not drafted. -/
def SeqLatencyMapStatement : Prop :=
  ∀ (σ τ α β γ : Type) (a : Stage σ α β) (b : Stage τ β γ) (Fa : List α → List β) (Nb : BeatMap β)
    (La Aa Lb Bb : Nat),
    PrefixMono Fa → Nb.Mono → a.Refines Fa → a.OutStable →
    a.LatencyBoundMap (BeatMap.ofSpec Fa) La → a.AcceptBound Aa →
    b.LatencyBoundMap Nb Lb → b.StallBound Bb →
    (a.seq b).LatencyBoundMap (fun xs => Nb (Fa xs)) (La + Lb + Bb) ∧ (a.seq b).AcceptBound (Aa + Bb)

/-! ### Open question (not a Lean statement)

Rate-aware stall bound for downsizers: input stalls in a window at most `B` plus output stalls plus `(ratio - 1)` per
input word accepted. Needed only to compose a downsizer as the second stage.
-/

end StreamLib
