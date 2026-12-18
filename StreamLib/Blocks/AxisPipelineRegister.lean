import StreamLib.Blocks.AxisRegister

namespace StreamLib.AxisPipelineRegister

/-- The state of LENGTH copies of a register, in upstream-to-downstream order. -/
def State (σ : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => σ × State σ n

/-- The generate loop composes LENGTH register stages. A zero-length chain is
    combinational. Each stage resets according to the supplied register model. -/
def chain {σ α : Type} (reg : Stage σ α α) : (length : Nat) → Stage (State σ length) α α
  | 0 => {
      init := ()
      fwd := fun _ v d => (v, d)
      bwd := fun _ _ _ r => r
      next := fun _ _ _ _ => () }
  | n + 1 => reg.seq (chain reg n)

/-- Sampled configuration REG_TYPE=2. Every ready and valid register is low
    after reset. Power-on payloads are zero, with no synchronous payload reset. -/
def stage (w length : Nat) :=
  chain (AxisRegister.stage w) length

theorem transferWitness :
    let s := stage 8 2
    let q := s.next s.init false 0 true
    let q' := s.next q true 257 true
    s.bwd q true 257 true = true ∧
      s.fwd (s.next q' false 0 true) false 0 = (true, 257) := by decide

/-- Clear the synchronous controls of all physical stages, preserving payloads. -/
def resetControls (w : Nat) : (length : Nat) →
    State (AxisRegister.State w) length → State (AxisRegister.State w) length
  | 0, _ => ()
  | n + 1, (s, rest) =>
    ({ s with ready := false, valid := false, tempValid := false }, resetControls w n rest)

/-- Initial state for a reset edge with arbitrary retained datapath values. -/
def afterReset (w length : Nat) (s : State (AxisRegister.State w) length) : Stage (State (AxisRegister.State w) length) (BitVec (w + 1)) (BitVec (w + 1)) :=
  { stage w length with init := resetControls w length s }

end StreamLib.AxisPipelineRegister
