import StreamLib.Netlist.Basic

namespace StreamLib.Netlist

/-- Word-level cells in a flattened two-state, positive-edge netlist.
    Wire 0 is false, wire 1 is true, followed by input and register bits,
    followed by cell outputs in topological order. -/
inductive CellOp where
  | mux | pmux | logicNot | logicAnd | logicOr | reduceOr
  | inv | and | or | eq | ne | lt | le | gt | ge
  | add | sub | mul | neg | shl | shift | shiftx

structure Cell where
  op : CellOp
  a : Array Nat
  b : Array Nat
  s : Array Nat
  width : Nat
  aSigned : Bool
  bSigned : Bool

def readWord (wires : Array Bool) (refs : Array Nat) : Nat := Id.run do
  let mut v := 0
  for k in [:refs.size] do
    if wires[refs[k]!]! then
      v := v ||| (1 <<< k)
  return v

def signedValue (v width : Nat) (isSigned : Bool) : Int :=
  if isSigned && v.testBit (width - 1) then (Int.ofNat v) - Int.ofNat (2^width)
  else Int.ofNat v

def encodeInt (v : Int) (width : Nat) : Nat :=
  (v % Int.ofNat (2^width)).toNat

def flag (b : Bool) : Nat := if b then 1 else 0

def parallelMux (a b s width count : Nat) : Nat := Id.run do
  if s == 0 then return a
  let mut result := 0
  let mut selected := false
  for k in [:count] do
    if s.testBit k then
      -- Multiple selects give undefined bits, completed with zero.
      if selected then return 0
      selected := true
      result := (b >>> (k * width)) % (2^width)
  return result

/-- Shift with zero fill. Negative amounts shift left; positive amounts
    shift right. For shiftx, out-of-range bits are X completed with zero,
    so the original A width is preserved rather than sign-extended. -/
def variableShift (a : Nat) (amount : Int) (width : Nat) : Nat :=
  if amount < 0 then
    let n := amount.natAbs
    if n >= width then 0 else a <<< n
  else a >>> amount.toNat

def Cell.value (c : Cell) (wires : Array Bool) : Nat :=
  let a := readWord wires c.a
  let b := readWord wires c.b
  let s := readWord wires c.s
  let bothSigned := c.aSigned && c.bSigned
  let ai := signedValue a c.a.size bothSigned
  let bi := signedValue b c.b.size bothSigned
  let aq := encodeInt ai c.width
  let bq := encodeInt bi c.width
  let unary := signedValue a c.a.size c.aSigned
  let shiftAmount := signedValue b c.b.size c.bSigned
  let result := match c.op with
    | .mux => if s == 0 then a else b
    | .pmux => parallelMux a b s c.width c.s.size
    | .logicNot => flag (a == 0)
    | .logicAnd => flag (a != 0 && b != 0)
    | .logicOr => flag (a != 0 || b != 0)
    | .reduceOr => flag (a != 0)
    | .inv => (2^c.width - 1) ^^^ encodeInt unary c.width
    | .and => aq &&& bq
    | .or => aq ||| bq
    | .eq => flag (ai == bi)
    | .ne => flag (ai != bi)
    | .lt => flag (ai < bi)
    | .le => flag (ai <= bi)
    | .gt => flag (ai > bi)
    | .ge => flag (ai >= bi)
    | .add => encodeInt (ai + bi) c.width
    | .sub => encodeInt (ai - bi) c.width
    | .mul => encodeInt (ai * bi) c.width
    | .neg => encodeInt (-unary) c.width
    | .shl => if b >= c.width then 0 else encodeInt unary c.width <<< b
    | .shift => variableShift (encodeInt unary (max c.width c.a.size)) shiftAmount c.width
    | .shiftx => variableShift a shiftAmount c.width
  result % (2^c.width)

def appendWord (wires : Array Bool) (value width : Nat) : Array Bool := Id.run do
  let mut result := wires
  for k in [:width] do
    result := result.push (value.testBit k)
  return result

structure Graph where
  inputs : List Port
  outputs : List Port
  initial : Array Bool
  cells : Array Cell
  data : Array Nat
  next : Array Nat

/-- Compute each cell once, then sample outputs and every D bit from the
    same pre-edge input and old register state. -/
def Graph.tick (g : Graph) (inputs q : Array Bool) : Array Bool × Array Bool := Id.run do
  let mut wires := #[false, true] ++ inputs ++ q
  for cell in g.cells do
    wires := appendWord wires (cell.value wires) cell.width
  return (g.data.map (fun k => wires[k]!), g.next.map (fun k => wires[k]!))

end StreamLib.Netlist
