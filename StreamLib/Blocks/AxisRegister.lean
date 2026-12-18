import StreamLib.Spec.Stage

namespace StreamLib.AxisRegister

/-- Skid mode with enabled TLAST and disabled KEEP/ID/DEST/USER.
    Payload bit 0 is TLAST, and bits w..1 are TDATA. -/
structure State (w : Nat) where
  ready : Bool
  valid : Bool
  data : BitVec (w + 1)
  tempValid : Bool
  tempData : BitVec (w + 1)
  deriving DecidableEq

/-- State update from the skid branch of axis_register.v, including writes
    of invalid payloads as in the RTL. The Stage represents cycles out of reset. -/
def nextState {w : Nat} (s : State w) (v : Bool) (d : BitVec (w + 1))
    (r : Bool) : State w :=
  let early := r || (!s.tempValid && (!s.valid || !v))
  let inputToOutput := s.ready && (r || !s.valid)
  let inputToTemp := s.ready && !(r || !s.valid)
  let tempToOutput := !s.ready && r
  { ready := early
    valid := if inputToOutput then v else if tempToOutput then s.tempValid else s.valid
    data := if inputToOutput then d else if tempToOutput then s.tempData else s.data
    tempValid := if inputToTemp then v else if tempToOutput then false else s.tempValid
    tempData := if inputToTemp then d else s.tempData }

/-- Post-reset ready, valid and temporary valid are low. Payloads start at zero under the RTL initial declarations. -/
def stage (w : Nat) : Stage (State w) (BitVec (w + 1)) (BitVec (w + 1)) where
  init := ⟨false, false, 0, false, 0⟩
  fwd := fun s _ _ => (s.valid, s.data)
  bwd := fun s _ _ _ => s.ready
  next := nextState

/-- Starting from the initial state, one ready cycle enables acceptance,
    and a subsequent offered word is presented at the output. -/
theorem transferWitness :
    let s := stage 8
    let q := s.next s.init false 0 true
    s.bwd q true 257 true = true ∧
      s.fwd (s.next q true 257 true) false 0 = (true, 257) := by decide

/-- REG_TYPE=0 has no registers and ignores reset. -/
def bypass (w : Nat) : Stage Unit (BitVec (w + 1)) (BitVec (w + 1)) where
  init := ()
  fwd := fun _ v d => (v, d)
  bwd := fun _ _ _ r => r
  next := fun _ _ _ _ => ()

structure SimpleState (w : Nat) where
  ready : Bool
  valid : Bool
  data : BitVec (w + 1)
  deriving DecidableEq

def simpleNext {w : Nat} (s : SimpleState w) (v : Bool) (d : BitVec (w + 1))
    (r : Bool) : SimpleState w :=
  let valid := if s.ready then v else if r then false else s.valid
  ⟨!valid, valid, if s.ready then d else s.data⟩

/-- REG_TYPE=1 resets ready and valid low. Data is initialized to zero at power-on,
    and a later reset may retain or overwrite the payload. Invalid input payloads
    are stored whenever the old ready register is high. -/
def simple (w : Nat) : Stage (SimpleState w) (BitVec (w + 1)) (BitVec (w + 1)) where
  init := ⟨false, false, 0⟩
  fwd := fun s _ _ => (s.valid, s.data)
  bwd := fun s _ _ _ => s.ready
  next := simpleNext

theorem bypassWitness : (bypass 8).fwd () true 257 = (true, 257) ∧
    (bypass 8).bwd () true 257 true = true := by decide

theorem simpleWitness :
    let s := simple 8
    let q := s.next s.init false 0 true
    s.bwd q true 257 true = true ∧
      s.fwd (s.next q true 257 true) false 0 = (true, 257) := by decide

/-- The same skid stage after a reset edge with retained datapath bits. -/
def afterReset (w : Nat) (data tempData : BitVec (w + 1)) : Stage (State w) (BitVec (w + 1)) (BitVec (w + 1)) :=
  { stage w with init := ⟨false, false, data, false, tempData⟩ }

/-- The same simple stage after a reset edge with retained datapath bits. -/
def simpleAfterReset (w : Nat) (data : BitVec (w + 1)) : Stage (SimpleState w) (BitVec (w + 1)) (BitVec (w + 1)) :=
  { simple w with init := ⟨false, false, data⟩ }

end StreamLib.AxisRegister
