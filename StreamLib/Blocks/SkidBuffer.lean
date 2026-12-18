import StreamLib.Spec.Stage

namespace StreamLib.SkidBuffer

structure CombState (w : Nat) where
  heldValid : Bool
  heldData : BitVec w
  deriving DecidableEq

structure RegState (w : Nat) where
  heldValid : Bool
  heldData : BitVec w
  valid : Bool
  data : BitVec w
  deriving DecidableEq

def combFwd {w : Nat} (lowpower : Bool) (s : CombState w) (v : Bool) (d : BitVec w) :
    Bool × BitVec w :=
  (v || s.heldValid, if s.heldValid then s.heldData else if !lowpower || v then d else 0)

def combNext {w : Nat} (lowpower : Bool) (s : CombState w) (v : Bool) (d : BitVec w)
    (r : Bool) : CombState w :=
  let (ov, _) := combFwd lowpower s v d
  { heldValid := if v && !s.heldValid && ov && !r then true else if r then false else s.heldValid
    heldData := if lowpower && (!ov || r) then 0 else if !s.heldValid then d else s.heldData }

/-- OPT_OUTREG=0, OPT_PASSTHROUGH=0, OPT_INITIAL=1. The hold valid bit resets
    low, so upstream ready is high. Hold data has a zero power-on value and
    is synchronously cleared only when OPT_LOWPOWER is enabled. -/
def comb (w : Nat) (lowpower : Bool := false) : Stage (CombState w) (BitVec w) (BitVec w) where
  init := ⟨false, 0⟩
  fwd := combFwd lowpower
  bwd := fun s _ _ _ => !s.heldValid
  next := combNext lowpower

def regNext {w : Nat} (lowpower : Bool) (s : RegState w) (v : Bool) (d : BitVec w)
    (r : Bool) : RegState w :=
  let advance := !s.valid || r
  { heldValid := if v && !s.heldValid && s.valid && !r then true
      else if r then false else s.heldValid
    heldData := if lowpower && advance then 0
      else if (!lowpower || v) && !s.heldValid then d else s.heldData
    valid := if advance then v || s.heldValid else s.valid
    data := if advance then
      if s.heldValid then s.heldData else if !lowpower || v then d else 0
      else s.data }

/-- OPT_OUTREG=1 with optional low-power mode and no passthrough. Both valid
    registers reset low. The two payload registers initialize to zero and
    synchronously reset to zero in low-power mode only. -/
def reg (w : Nat) (lowpower : Bool := false) : Stage (RegState w) (BitVec w) (BitVec w) where
  init := ⟨false, 0, false, 0⟩
  fwd := fun s _ _ => (s.valid, s.data)
  bwd := fun s _ _ _ => !s.heldValid
  next := regNext lowpower

theorem combWitness : (comb 8).bwd (comb 8).init true 42 true = true ∧
    (comb 8).fwd (comb 8).init true 42 = (true, 42) := by decide

theorem regWitness (lowpower : Bool) :
    let s := reg 8 lowpower
    s.bwd s.init true 42 true = true ∧
      s.fwd (s.next s.init true 42 true) false 0 = (true, 42) := by
  cases lowpower <;> decide

/-- A reset edge clears heldValid and retains the sampled hold data unless
    low-power mode clears it. -/
def combAfterReset (w : Nat) (lowpower : Bool) (held : BitVec w) : Stage (CombState w) (BitVec w) (BitVec w) :=
  { comb w lowpower with init := ⟨false, if lowpower then 0 else held⟩ }

/-- A reset edge clears both valid bits and, in low-power mode, both words. -/
def regAfterReset (w : Nat) (lowpower : Bool) (held output : BitVec w) : Stage (RegState w) (BitVec w) (BitVec w) :=
  { reg w lowpower with init :=
    ⟨false, if lowpower then 0 else held, false, if lowpower then 0 else output⟩ }

end StreamLib.SkidBuffer
