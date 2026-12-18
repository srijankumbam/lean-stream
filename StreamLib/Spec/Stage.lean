/-
Spec v3, signed off at gate G2 on 2026-12-18 (orchestration/DECISIONS/ADR-002-G2-spec-signoff.md). Locked by
`spec.lock`: statements change only through an ADR the student approves.

A single-input, single-output streaming stage, its runs, and sequential composition.

Design choice (AXI-Stream rule "valid must not depend on ready"): the forward outputs `fwd` (output valid and data)
see the stage state and the upstream valid/data, but never the downstream ready. The upstream ready `bwd` may depend
on the downstream ready combinationally (as in a bypass register). This is what makes sequential composition
well-defined without combinational loops.

Environments are open-loop sequences. Because stages are deterministic and `fwd` never reads downstream ready, any
causal closed-loop run (including a sink whose ready depends combinationally on valid) induces a concrete open-loop
`Env`, so quantifying over all open-loop environments covers every reactive environment for trace properties
(review R-001 F-6).

Reset: there is no reset input. `init` is the state immediately after reset is released, and runs are cycles out of
reset. Blocks differ here (axis_register's ready register resets low, the ZipCPU skid buffer's resets high); each
block model documents its own reset state.
-/
import StreamLib.Spec.Chan

namespace StreamLib

/-- A synchronous valid/ready stage from a stream of `α` to a stream of `β`, with state `σ`. -/
structure Stage (σ α β : Type) where
  init : σ
  /-- `(state, inValid, inData) ↦ (outValid, outData)`. Must not depend on downstream ready. -/
  fwd  : σ → Bool → α → Bool × β
  /-- `(state, inValid, inData, outReady) ↦ inReady`. -/
  bwd  : σ → Bool → α → Bool → Bool
  /-- `(state, inValid, inData, outReady) ↦ next state`. -/
  next : σ → Bool → α → Bool → σ

/-- An environment for a stage: upstream valid and data, and downstream ready, per cycle. -/
structure Env (α : Type) where
  inValid  : Nat → Bool
  inData   : Nat → α
  outReady : Nat → Bool

namespace Stage

variable {σ α β γ τ : Type}

/-- The stage's state at cycle `t` under environment `e`. -/
def state (s : Stage σ α β) (e : Env α) : Nat → σ
  | 0 => s.init
  | t + 1 => s.next (s.state e t) (e.inValid t) (e.inData t) (e.outReady t)

/-- The input channel of a run. -/
def inChan (s : Stage σ α β) (e : Env α) : Chan α where
  valid := e.inValid
  data  := e.inData
  ready := fun t => s.bwd (s.state e t) (e.inValid t) (e.inData t) (e.outReady t)

/-- The output channel of a run. -/
def outChan (s : Stage σ α β) (e : Env α) : Chan β where
  valid := fun t => (s.fwd (s.state e t) (e.inValid t) (e.inData t)).1
  data  := fun t => (s.fwd (s.state e t) (e.inValid t) (e.inData t)).2
  ready := e.outReady

/-- Sequential composition `a ⨾ b`: the output of `a` feeds the input of `b`. -/
def seq (a : Stage σ α β) (b : Stage τ β γ) : Stage (σ × τ) α γ where
  init := (a.init, b.init)
  fwd := fun st v d =>
    let m := a.fwd st.1 v d
    b.fwd st.2 m.1 m.2
  bwd := fun st v d r =>
    let m := a.fwd st.1 v d
    a.bwd st.1 v d (b.bwd st.2 m.1 m.2 r)
  next := fun st v d r =>
    let m := a.fwd st.1 v d
    let rMid := b.bwd st.2 m.1 m.2 r
    (a.next st.1 v d rMid, b.next st.2 m.1 m.2 r)

end Stage

end StreamLib
