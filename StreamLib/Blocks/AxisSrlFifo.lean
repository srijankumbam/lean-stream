import StreamLib.Spec.Stage

namespace StreamLib.AxisSrlFifo

/-- The count register is clog2(DEPTH+1) bits wide. Data slots are numbered
    from the newest (0) to the oldest occupied slot (count-1). -/
structure State (w depth : Nat) where
  count : BitVec (Nat.log2 depth + 1)
  full : Bool
  empty : Bool
  data : List (BitVec (w + 1))
  deriving DecidableEq

def nextState {w depth : Nat} (s : State w depth) (v : Bool) (d : BitVec (w + 1))
    (r : Bool) : State w depth :=
  let accept := v && !s.full
  let both := r && accept
  let pop := r && !s.empty
  let shift := both || (!pop && accept)
  let inc := if both then s.count == 0 else !pop && accept
  let dec := !both && pop
  { count := if inc then s.count + 1 else if dec then s.count - 1 else s.count
    full := if both then s.full else if pop then false
      else if accept then s.count == BitVec.ofNat _ (depth - 1) else s.full
    empty := if both then false else if pop then s.count == 1
      else if accept then false else s.empty
    data := if shift then (d :: s.data).take depth else s.data }

/-- DEPTH > 0, with TLAST enabled and other sidebands disabled. Reset clears
    count and full and sets empty. The shift memory has zero power-on values
    but is not synchronously cleared. The Yosys memory read uses the low address
    bits of count-1 (including the underflow at count=0). Unmapped slots
    are completed with zero. For power-of-two depths this selects the last
    physical slot when empty. -/
def stage (w depth : Nat) : Stage (State w depth) (BitVec (w + 1)) (BitVec (w + 1)) where
  init := ⟨0, false, true, List.replicate depth 0⟩
  fwd := fun s _ _ => (!s.empty, s.data[(s.count - 1).toNat % (2 ^ (Nat.log2 (depth - 1) + 1))]?.getD 0)
  bwd := fun s _ _ _ => !s.full
  next := nextState

theorem transferWitness :
    let s := stage 8 2
    s.bwd s.init true 257 true = true ∧
      s.fwd (s.next s.init true 257 true) false 0 = (true, 257) := by decide

/-- Reset clears control registers while preserving the post-edge memory. -/
def afterReset (w depth : Nat) (mem : List (BitVec (w + 1))) : Stage (State w depth) (BitVec (w + 1)) (BitVec (w + 1)) :=
  { stage w depth with init := ⟨0, false, true, mem⟩ }

end StreamLib.AxisSrlFifo
