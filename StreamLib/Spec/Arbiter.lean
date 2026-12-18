/-
Spec v3, signed off at gate G2 on 2026-12-18 (orchestration/DECISIONS/ADR-002-G2-spec-signoff.md). Locked by
`spec.lock`: statements change only through an ADR the student approves.
Spec extension W-001 (2 of 4): `n`-input, one-output arbiters, and a stall-relative bounded-wait contract for a
packet-locking round-robin arbiter (`axis_arb_mux` with `ARB_TYPE_ROUND_ROBIN = 1`, `LAST_ENABLE = 1`).

Review R-001 F-7: `axis_arb_mux` holds a grant until the granted port transfers a beat with `tlast` set. If that port
drops `tvalid` in the middle of a packet, which `Chan.SourceStable` allows, every other port waits forever even
though the output is always ready. So bounded wait cannot hold under source stability alone. It needs three things
about the sources, and all three are stated here as explicit assumptions:
  (a) a packet-end predicate `isLast` on the data,
  (b) a maximum packet length `P` (beats per packet, `tlast` beat included),
  (c) intra-packet continuity: once a source has started a packet it offers its next beat within `gap` cycles
      (`gap = 0`: no bubbles inside a packet).
The wait is stall-relative, like `AcceptBound`: each downstream stall extends the deadline by one cycle.
ADR-002 answer (a): the three assumptions are accepted, and the starvation of `axis_arb_mux` when a source pauses
mid-packet is reported as a finding of the evaluation (RQ5), not hidden by the contract.

Interface design: an `ArbStage` is a `Stage` with `n` input channels. The same AXI rule is built in: the output
valid/data (`fwd`) never sees the downstream ready, and the per-port input readies (`bwd`) may. `axis_arb_mux`
satisfies a stronger form (its input readies and output valid are registered).

This file adds definitions only. It does not change `Chan.lean`, `Stage.lean` or `Contracts.lean`.
-/
import StreamLib.Spec.Contracts

namespace StreamLib

namespace Chan

variable {α : Type}

/-- Beats of the current, unfinished packet transferred strictly before cycle `t`: reset to zero by a transfer whose
data satisfies `isLast`. `0 < openBeats isLast t` means the source is in the middle of a packet. -/
def openBeats (c : Chan α) (isLast : α → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    if c.fire t then (if isLast (c.data t) then 0 else c.openBeats isLast t + 1) else c.openBeats isLast t

/-- Every packet on the channel has at most `P` beats: at most `P - 1` non-last beats are ever transferred in a row.
(Assumption (b).) -/
def MaxPacket (c : Chan α) (isLast : α → Bool) (P : Nat) : Prop :=
  ∀ t, c.openBeats isLast t < P

/-- Intra-packet continuity: while the source is in the middle of a packet, it raises `valid` within `gap` cycles.
With `SourceStable`, `valid` then stays high until the beat transfers. (Assumption (c).) -/
def PacketContinuous (c : Chan α) (isLast : α → Bool) (gap : Nat) : Prop :=
  ∀ t, 0 < c.openBeats isLast t → ∃ s, t ≤ s ∧ s ≤ t + gap ∧ c.valid s = true

end Chan

/-- A synchronous arbiter with `n` valid/ready inputs carrying `α` and one valid/ready output carrying `β`. -/
structure ArbStage (n : Nat) (σ α β : Type) where
  init : σ
  /-- `(state, inValids, inDatas) ↦ (outValid, outData)`. Must not depend on downstream ready. -/
  fwd  : σ → (Fin n → Bool) → (Fin n → α) → Bool × β
  /-- `(state, inValids, inDatas, outReady) ↦ (port ↦ inReady)`. -/
  bwd  : σ → (Fin n → Bool) → (Fin n → α) → Bool → Fin n → Bool
  /-- `(state, inValids, inDatas, outReady) ↦ next state`. -/
  next : σ → (Fin n → Bool) → (Fin n → α) → Bool → σ

/-- An environment for an arbiter: each upstream port's valid and data, and the downstream ready, per cycle. -/
structure ArbEnv (n : Nat) (α : Type) where
  inValid  : Fin n → Nat → Bool
  inData   : Fin n → Nat → α
  outReady : Nat → Bool

namespace ArbStage

variable {n : Nat} {σ α β : Type}

/-- The arbiter's state at cycle `t` under environment `e`. -/
def state (s : ArbStage n σ α β) (e : ArbEnv n α) : Nat → σ
  | 0 => s.init
  | t + 1 => s.next (s.state e t) (fun i => e.inValid i t) (fun i => e.inData i t) (e.outReady t)

/-- Input channel `i` of a run. -/
def inChan (s : ArbStage n σ α β) (e : ArbEnv n α) (i : Fin n) : Chan α where
  valid := e.inValid i
  data  := e.inData i
  ready := fun t => s.bwd (s.state e t) (fun j => e.inValid j t) (fun j => e.inData j t) (e.outReady t) i

/-- The output channel of a run. -/
def outChan (s : ArbStage n σ α β) (e : ArbEnv n α) : Chan β where
  valid := fun t => (s.fwd (s.state e t) (fun j => e.inValid j t) (fun j => e.inData j t)).1
  data  := fun t => (s.fwd (s.state e t) (fun j => e.inValid j t) (fun j => e.inData j t)).2
  ready := e.outReady

/-- Every upstream source obeys the AXI-Stream rule. -/
def Admissible (s : ArbStage n σ α β) (e : ArbEnv n α) : Prop :=
  ∀ i, (s.inChan e i).SourceStable

/-- Admissible, and every source obeys the packet assumptions (a)-(c) for packet-end predicate `isLast`, maximum
packet length `P` and intra-packet gap `gap`. -/
def PacketAdmissible (s : ArbStage n σ α β) (isLast : α → Bool) (P gap : Nat) (e : ArbEnv n α) : Prop :=
  s.Admissible e ∧ ∀ i, (s.inChan e i).MaxPacket isLast P ∧ (s.inChan e i).PacketContinuous isLast gap

/-- Total number of transfers on all input ports strictly before cycle `t`. -/
def inCount (s : ArbStage n σ α β) (e : ArbEnv n α) (t : Nat) : Nat :=
  ((List.finRange n).map fun i => (s.inChan e i).count t).sum

/-- Stall-relative bounded wait, per port: if port `i` offers data at cycle `t`, the offer is accepted by any cycle
`T` with `T ≥ t + W + (output stalls in [t, T])`, provided all sources obey the packet assumptions. `W` is a
function of the block's parameters; for packet-locking round robin it is expected to grow like
`n * P * (gap + 1)`, the time for every other port to send one maximal packet. The exact `W` for `axis_arb_mux` is
fixed when its proof is written (it also pays for the block's input and output registers). -/
def BoundedWait (s : ArbStage n σ α β) (isLast : α → Bool) (P gap W : Nat) : Prop :=
  ∀ e, s.PacketAdmissible isLast P gap e → ∀ i t, e.inValid i t = true →
    ∀ T, t + W + (s.outChan e).stalls t (T + 1) ≤ T → (s.inChan e i).count t < (s.inChan e i).count (T + 1)

/-- Safety for a packet multiplexer. There is one assignment `src` of a source port to every output beat, fixed for
the whole run, such that at every cycle: (1) the output beats assigned to port `i`, in order, are a prefix of what
port `i` sent (nothing dropped, duplicated, reordered or invented), and (2) two consecutive output beats come from
different ports only if the first one ends a packet (packets are never interleaved). Stated under the plain
`Admissible` assumption: packet atomicity must not depend on the sources' packet discipline. -/
def RefinesMerge (s : ArbStage n σ α α) (isLast : α → Bool) : Prop :=
  ∀ e, s.Admissible e → ∃ src : Nat → Fin n, ∀ t,
    let outs := (List.range ((s.outChan e).count t)).zip ((s.outChan e).transfers t)
    (∀ i, ((outs.filter fun p => src p.1 == i).map Prod.snd) <+: (s.inChan e i).transfers t) ∧
    (∀ p ∈ outs.zip outs.tail, src p.1.1 = src p.2.1 ∨ isLast p.1.2 = true)

/-- Capacity: at most `C` items (summed over all ports) are inside the arbiter at any time. -/
def Capacity (s : ArbStage n σ α β) (C : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ t, s.inCount e t ≤ (s.outChan e).count t + C

/-- The arbiter's output obeys the AXI-Stream source rule, so it can feed a `Stage`. -/
def OutStable (s : ArbStage n σ α β) : Prop :=
  ∀ e, s.Admissible e → (s.outChan e).SourceStable

/-- Non-vacuity, per port: for every port `i` there is a packet-admissible run in which only port `i` ever offers
data, and its first item is accepted and an item leaves. This rules out an arbiter that never grants some port (which
would satisfy `RefinesMerge`, `Capacity` and `OutStable`) and, with `BoundedWait`, one that grants nobody. -/
def NonVacuous (s : ArbStage n σ α β) (isLast : α → Bool) (P gap : Nat) : Prop :=
  ∀ i, ∃ e, s.PacketAdmissible isLast P gap e ∧ (∀ j, j ≠ i → ∀ t, e.inValid j t = false) ∧
    ∃ tIn tOut, (s.inChan e i).TransferAt 0 tIn ∧ (s.outChan e).TransferAt 0 tOut

end ArbStage

/-- The full contract for a packet-locking arbiter with bounded wait `W`. -/
structure ArbContract {n : Nat} {σ α : Type} (s : ArbStage n σ α α) (isLast : α → Bool) (P gap C W : Nat) : Prop
    where
  refines    : s.RefinesMerge isLast
  capacity   : s.Capacity C
  outStable  : s.OutStable
  wait       : s.BoundedWait isLast P gap W
  nonVacuous : s.NonVacuous isLast P gap

end StreamLib
