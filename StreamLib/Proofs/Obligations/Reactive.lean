import StreamLib.Spec.Stage

namespace StreamLib

/-- A deterministic causal environment. Histories are in chronological order.
The source sees previous upstream ready signals. The sink also sees the
current output offer, which is available before downstream ready is chosen. -/
structure Reactive (α β : Type) where
  src : List Bool → Bool × α
  sink : List (Bool × β) → Bool × β → Bool

namespace Reactive

variable {σ α β : Type}

/-- The closed-loop configuration at the start of a cycle. -/
structure Snapshot (σ β : Type) where
  stageState : σ
  pastInReady : List Bool
  pastOut : List (Bool × β)

/-- All channel signals observed in one closed-loop cycle. -/
structure Cycle (α β : Type) where
  input : Bool × α
  output : Bool × β
  inReady : Bool
  outReady : Bool

def sample (s : Stage σ α β) (r : Reactive α β) (q : Snapshot σ β) : Cycle α β :=
  let i := r.src q.pastInReady
  let o := s.fwd q.stageState i.1 i.2
  let ready := r.sink q.pastOut o
  ⟨i, o, s.bwd q.stageState i.1 i.2 ready, ready⟩

/-- Execute the feedback loop from the initial stage state and empty histories. -/
def run (s : Stage σ α β) (r : Reactive α β) : Nat → Snapshot σ β
  | 0 => ⟨s.init, [], []⟩
  | t + 1 =>
    let q := run s r t
    let c := sample s r q
    ⟨s.next q.stageState c.input.1 c.input.2 c.outReady,
      q.pastInReady ++ [c.inReady], q.pastOut ++ [c.output]⟩

/-- The exogenous signals observed during the closed-loop execution. -/
def inducedEnv (s : Stage σ α β) (r : Reactive α β) : Env α where
  inValid := fun t => (sample s r (run s r t)).input.1
  inData := fun t => (sample s r (run s r t)).input.2
  outReady := fun t => (sample s r (run s r t)).outReady

theorem state_inducedEnv (s : Stage σ α β) (r : Reactive α β) (t : Nat) :
    s.state (inducedEnv s r) t = (run s r t).stageState := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Stage.state, run]
    rw [ih]
    rfl

end Reactive

/-- Both channel traces obtained by executing the causal feedback loop. -/
def ClosedLoopTrace {σ α β : Type} (s : Stage σ α β) (r : Reactive α β) :
    Chan α × Chan β :=
  let cycle := fun t => r.sample s (r.run s t)
  (⟨fun t => (cycle t).input.1, fun t => (cycle t).inReady, fun t => (cycle t).input.2⟩,
   ⟨fun t => (cycle t).output.1, fun t => (cycle t).outReady, fun t => (cycle t).output.2⟩)

namespace Stage

variable {σ α β : Type}

/-- Every execution of a causal reactive environment has identical input and
output traces under its induced open-loop environment. -/
theorem reactive_induces_env (s : Stage σ α β) (r : Reactive α β) :
    ∃ e : Env α, ClosedLoopTrace s r = (s.inChan e, s.outChan e) := by
  refine ⟨Reactive.inducedEnv s r, ?_⟩
  simp only [ClosedLoopTrace, Stage.inChan, Stage.outChan,
    Reactive.state_inducedEnv]
  rfl

end Stage

end StreamLib
