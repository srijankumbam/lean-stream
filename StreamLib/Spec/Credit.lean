/-
Spec v3, signed off at gate G2 on 2026-12-18 (orchestration/DECISIONS/ADR-002-G2-spec-signoff.md). Locked by
`spec.lock`: statements change only through an ADR the student approves.
Spec extension W-001 (3 of 4): credit-based flow control, for `bsg_ready_to_credit_flow_converter` (BaseJump STL).

How a credit link works. The sender starts with `C0` credits, one per free slot in the receiver's buffer. It sends
a beat only when it holds a credit, and spends one credit per beat. The forward channel has no `ready`: the receiver
must take every beat it is sent. When the receiver frees buffer slots, it returns credits on a separate one-bit
channel. With decimation `d`, one returned credit pulse is worth `d` credits (the receiver sends one pulse per `d`
freed slots). `bsg_ready_to_credit_flow_converter` is the sender side: its input `ready_and_o` is "credit count is
not zero", its output `v_o = v_i & ready_and_o`, and its counter adds `decimation_p` per `credit_i` pulse and
subtracts one per beat sent. It carries no data; the data wires run beside it.

Modeling choices. The forward channel and the credit-return channel are ordinary `Chan`s whose `ready` is constantly
true (review R-001 F-7), so `fire`, `count` and `stalls` work unchanged. The sender is its own structure, because it
has a credit input instead of a downstream ready. A credit pulse received in cycle `t` takes effect from cycle `t + 1`
(the counter is a register). Overflow of the receiver means a cycle where the sender offers a beat and the receiver's
`ready` is low: the credit protocol has no way to hold that beat, so it is lost.

Contracts:
  * sender side: `CreditSafe` (never sends a beat it has no credit for), `CreditLive` (uses an available credit at
    once), `PassThrough` (adds no buffering or delay of its own), `NonVacuous` (sends a beat that needed a returned
    credit);
  * link side: `creditLink` closes the loop between a sender and an ordinary `Stage` as receiver, with credit
    return latency `R` and decimation `d`, and is itself a `Stage`, so every contract in `Contracts.lean` applies to
    it. Statements: no overflow, latency, acceptance in terms of the credit round trip, and full throughput when the
    initial credits cover the round trip.

This file adds definitions only. It does not change `Chan.lean`, `Stage.lean` or `Contracts.lean`.
-/
import StreamLib.Spec.FifoOccupancy

namespace StreamLib

/-- The sending side of a credit link: valid/ready input carrying `α`, valid-only output carrying `α`, and a credit
pulse input. -/
structure CreditSender (σ α : Type) where
  init : σ
  /-- `(state, inValid, inData) ↦ (outValid, outData)`. Sees neither the credit input nor the receiver. -/
  fwd  : σ → Bool → α → Bool × α
  /-- `(state, inValid, inData) ↦ inReady`. -/
  bwd  : σ → Bool → α → Bool
  /-- `(state, inValid, inData, creditPulse) ↦ next state`. -/
  next : σ → Bool → α → Bool → σ

/-- An environment for a credit sender: upstream valid and data, and the credit pulses returned by the receiver. -/
structure CreditEnv (α : Type) where
  inValid  : Nat → Bool
  inData   : Nat → α
  creditIn : Nat → Bool

namespace CreditSender

variable {σ α : Type}

/-- The sender's state at cycle `t`. -/
def state (s : CreditSender σ α) (e : CreditEnv α) : Nat → σ
  | 0 => s.init
  | t + 1 => s.next (s.state e t) (e.inValid t) (e.inData t) (e.creditIn t)

/-- The valid/ready input channel. -/
def inChan (s : CreditSender σ α) (e : CreditEnv α) : Chan α where
  valid := e.inValid
  data  := e.inData
  ready := fun t => s.bwd (s.state e t) (e.inValid t) (e.inData t)

/-- The forward channel to the receiver. `ready` is constantly true: every beat offered is a beat sent. -/
def outChan (s : CreditSender σ α) (e : CreditEnv α) : Chan α where
  valid := fun t => (s.fwd (s.state e t) (e.inValid t) (e.inData t)).1
  data  := fun t => (s.fwd (s.state e t) (e.inValid t) (e.inData t)).2
  ready := fun _ => true

/-- The credit-return channel: one transfer per credit pulse. -/
def creditChan (e : CreditEnv α) : Chan Unit where
  valid := e.creditIn
  data  := fun _ => ()
  ready := fun _ => true

/-- The upstream source obeys the AXI-Stream rule. The credit pulses are arbitrary. -/
def Admissible (s : CreditSender σ α) (e : CreditEnv α) : Prop := (s.inChan e).SourceStable

/-- The receiver returns credits honestly, as seen by a sender with `C0` initial credits, decimation `d` and a credit
counter that holds values up to `Cmax`: the credits granted so far never exceed `Cmax` plus the beats already sent.
This is what keeps `bsg_counter_up_down_variable` from wrapping. -/
def CreditBounded (s : CreditSender σ α) (C0 d Cmax : Nat) (e : CreditEnv α) : Prop :=
  ∀ t, C0 + d * (creditChan e).count t ≤ Cmax + (s.outChan e).count t

/-- Credit safety: the beats sent up to and including cycle `t` never exceed the initial credits plus the credits
received strictly before cycle `t`. So outstanding credits never exceed `C0`, and a credit returned in cycle `t` is
usable from cycle `t + 1`. No honesty assumption on the receiver: a sender must stay safe even if the receiver
over-returns credits. -/
def CreditSafe (s : CreditSender σ α) (C0 d : Nat) : Prop :=
  ∀ e, s.Admissible e → ∀ t, (s.outChan e).count (t + 1) ≤ C0 + d * (creditChan e).count t

/-- Credit liveness: if upstream offers data at cycle `t` and the sender holds a credit (beats sent so far are fewer
than the credits received so far), the data is accepted at cycle `t`. Assumes honest credit return. -/
def CreditLive (s : CreditSender σ α) (C0 d Cmax : Nat) : Prop :=
  ∀ e, s.Admissible e → s.CreditBounded C0 d Cmax e → ∀ t, e.inValid t = true →
    (s.outChan e).count t < C0 + d * (creditChan e).count t → (s.inChan e).fire t = true

/-- The sender adds no buffering or delay: a beat is sent in exactly the cycle it is accepted, with the same data. -/
def PassThrough (s : CreditSender σ α) : Prop :=
  ∀ e, s.Admissible e → ∀ t,
    (s.outChan e).fire t = (s.inChan e).fire t ∧ ((s.inChan e).fire t = true → (s.outChan e).data t = e.inData t)

/-- Non-vacuity: some admissible, honest run sends beat number `C0`, which needs at least one returned credit. Rules
out a sender that never sends (it satisfies `CreditSafe`) and one that ignores returned credits. -/
def NonVacuous (s : CreditSender σ α) (C0 d Cmax : Nat) : Prop :=
  ∃ e, s.Admissible e ∧ s.CreditBounded C0 d Cmax e ∧
    ∃ tIn tOut, (s.inChan e).TransferAt C0 tIn ∧ (s.outChan e).TransferAt C0 tOut

end CreditSender

/-- The full contract for a credit sender with `C0` initial credits, decimation `d` and counter limit `Cmax`. -/
structure CreditSenderContract {σ α : Type} (s : CreditSender σ α) (C0 d Cmax : Nat) : Prop where
  safe        : s.CreditSafe C0 d
  live        : s.CreditLive C0 d Cmax
  passThrough : s.PassThrough
  nonVacuous  : s.NonVacuous C0 d Cmax

/-! ### The closed credit link -/

namespace Stage

variable {σ α β : Type}

/-- Receiver requirement: whenever fewer than `D` items are inside, the receiver is ready. Stated for every
environment (no admissibility), because the forward channel of a credit link is not an AXI source. A FIFO of depth
`D` whose ready is "not full" satisfies it. -/
def ReadyWhenRoom (s : Stage σ α β) (D : Nat) : Prop :=
  ∀ e t, (s.inChan e).count t < (s.outChan e).count t + D → (s.inChan e).ready t = true

end Stage

/-- State of a credit link: sender, receiver, credit pulses in flight (oldest first; length `R`), and dequeues
counted towards the next pulse. -/
abbrev CreditLinkState (σ τ : Type) : Type := σ × τ × List Bool × Nat

/-- A credit link as a single `Stage`: sender `snd`, then receiver `rcv`, with the credit loop closed inside.
The receiver sends one credit pulse per `d` items that leave it (`d ≥ 1`); a pulse reaches the sender `R` cycles
later (`R = 0`: the same cycle). The link's input is the sender's input; its output is the receiver's output; its
downstream ready is the receiver's downstream ready. -/
def creditLink {σ τ α β : Type} (snd : CreditSender σ α) (rcv : Stage τ α β) (R d : Nat) :
    Stage (CreditLinkState σ τ) α β where
  init := (snd.init, rcv.init, List.replicate R false, 0)
  fwd st v x :=
    let m := snd.fwd st.1 v x
    rcv.fwd st.2.1 m.1 m.2
  bwd st v x _ := snd.bwd st.1 v x
  next st v x r :=
    let m := snd.fwd st.1 v x
    let deq := (rcv.fwd st.2.1 m.1 m.2).1 && r
    let cnt := if deq then st.2.2.2 + 1 else st.2.2.2
    let pulse := deq && cnt == d
    let credit := st.2.2.1.headD pulse
    let pipe := match st.2.2.1 with
      | [] => []
      | _ :: rest => rest ++ [pulse]
    (snd.next st.1 v x credit, rcv.next st.2.1 m.1 m.2 r, pipe, if pulse then 0 else cnt)

namespace CreditLink

variable {σ τ α β : Type}

/-- The forward channel between sender and receiver inside a link run. Its `ready` is the receiver's ready, so a
stall on it is an overflow. -/
def midChan (snd : CreditSender σ α) (rcv : Stage τ α β) (R d : Nat) (e : Env α) : Chan α where
  valid := fun t => (snd.fwd ((creditLink snd rcv R d).state e t).1 (e.inValid t) (e.inData t)).1
  data  := fun t => (snd.fwd ((creditLink snd rcv R d).state e t).1 (e.inValid t) (e.inData t)).2
  ready := fun t =>
    let st := (creditLink snd rcv R d).state e t
    let m := snd.fwd st.1 (e.inValid t) (e.inData t)
    rcv.bwd st.2.1 m.1 m.2 (e.outReady t)

/-- The receiver never overflows: the sender never offers a beat the receiver refuses. -/
def NoOverflow (snd : CreditSender σ α) (rcv : Stage τ α β) (R d : Nat) : Prop :=
  ∀ e, (creditLink snd rcv R d).Admissible e → ∀ t, (midChan snd rcv R d e).stall t = false

end CreditLink

/-! ### Credit-link statements (proof targets)

Candidates in the sense of `Contracts.lean`: checked by bounded sweeps in `orchestration/reviews/W-001/`, revised by
an ADR if a proof attempt finds one false. ADR-002 answer (c): the constants are proof targets. Each statement
claims a sufficient condition only; tightness of a constant or threshold is claimed (in the paper) only where it is
proved. Bounded sweeps suggest the throughput threshold is tight for `d = 1` and are inconclusive for `d = 2`. Throughout, `R` is the credit return latency, `d ≥ 1` the decimation and
`Lr` the receiver's latency; the credit round trip is `Lr + R + 1` cycles (receiver latency, return wire, and one
cycle for the sender's counter register). The throughput statement uses the receiver's empty latency `L0` instead. -/

/-- Receiver never overflows: if the sender is credit-safe and the receiver has room for at least the `C0` initial
credits, no beat is ever lost. -/
def CreditLinkNoOverflowStatement : Prop :=
  ∀ (σ τ α β : Type) (snd : CreditSender σ α) (rcv : Stage τ α β) (C0 d D R : Nat),
    1 ≤ d → C0 ≤ D → snd.CreditSafe C0 d → rcv.ReadyWhenRoom D →
    CreditLink.NoOverflow snd rcv R d

/-- Latency through the link is the receiver's latency: the sender adds no delay, and nothing is lost. -/
def CreditLinkLatencyStatement : Prop :=
  ∀ (σ τ α β : Type) (snd : CreditSender σ α) (rcv : Stage τ α β) (C0 d D R Lr : Nat),
    1 ≤ d → C0 ≤ D → snd.CreditSafe C0 d → snd.PassThrough → rcv.ReadyWhenRoom D → rcv.LatencyBound Lr →
    (creditLink snd rcv R d).LatencyBound Lr

/-- Acceptance within one credit round trip: data offered at cycle `t` is accepted within `Lr + R + 1` cycles plus
downstream stalls. Needs at least one full pulse's worth of initial credits (`d ≤ C0`); with fewer, the receiver can
drain without ever completing a pulse, and the link deadlocks. -/
def CreditLinkAcceptStatement : Prop :=
  ∀ (σ τ α : Type) (snd : CreditSender σ α) (rcv : Stage τ α α) (C0 d Cmax D R Lr : Nat),
    1 ≤ d → d ≤ C0 → C0 ≤ D → C0 ≤ Cmax →
    snd.CreditSafe C0 d → snd.CreditLive C0 d Cmax → snd.PassThrough →
    rcv.ReadyWhenRoom D → rcv.Refines id → rcv.LatencyBound Lr →
    (creditLink snd rcv R d).AcceptBound (Lr + R + 1)

/-- Throughput: if the initial credits cover the round trip through an empty receiver (`C0 ≥ L0 + R + d`, where `L0`
is the receiver's empty latency from `LatencyOccupancyBound` and `d - 1` pays for dequeues waiting to complete a
pulse), then over any window the link stalls its upstream at most `R + d` cycles more than downstream stalls it: full
rate whenever downstream allows it. The constant is the credit return lag after downstream resumes (return latency
plus completing a pulse); it does not depend on the receiver's depth or latency. It is the smallest constant found by
the bounded sweeps in `orchestration/reviews/W-001/` (receivers with `L0 = 1` and `L0 = 2`); this statement claims it
is sufficient, not that it is the smallest. The worst-case
`LatencyBound` of a FIFO receiver grows with its depth, so it cannot be used in the threshold. Below the threshold the
link runs at about `C0 / (L0 + R + d)` beats per cycle, and no constant stall bound exists. -/
def CreditLinkThroughputStatement : Prop :=
  ∀ (σ τ α : Type) (snd : CreditSender σ α) (rcv : Stage τ α α) (C0 d Cmax D R L0 : Nat),
    1 ≤ d → L0 + R + d ≤ C0 → C0 ≤ D → C0 ≤ Cmax →
    snd.CreditSafe C0 d → snd.CreditLive C0 d Cmax → snd.PassThrough →
    rcv.ReadyWhenRoom D → rcv.Refines id → rcv.LatencyOccupancyBound L0 →
    (creditLink snd rcv R d).StallBound (R + d)

end StreamLib
