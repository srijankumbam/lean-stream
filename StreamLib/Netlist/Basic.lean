import Lean

namespace StreamLib.Netlist

/-- Two-state Boolean expressions. The two input namespaces are current-cycle
    primary inputs and the old values of positive-edge registers. -/
inductive Expr where
  | constant (value : Bool)
  | input (index : Nat)
  | reg (index : Nat)
  | inv (a : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | xor (a b : Expr)
  | mux (select a b : Expr)

def Expr.eval (i q : Nat → Bool) : Expr → Bool
  | .constant v => v
  | .input n => i n
  | .reg n => q n
  | .inv a => !(a.eval i q)
  | .and a b => a.eval i q && b.eval i q
  | .or a b => a.eval i q || b.eval i q
  | .xor a b => a.eval i q != b.eval i q
  | .mux s a b => if s.eval i q then b.eval i q else a.eval i q

/-- Words are least-significant bit first, as in Yosys JSON. -/
abbrev Word := List Expr

namespace Word

def bit (w : Word) (n : Nat) : Expr := w.getD n (.constant false)

def resize (w : Word) (n : Nat) (signed : Bool) : Word :=
  (w ++ List.replicate n (if signed then w.getLastD (.constant false) else .constant false)).take n

def nonzero (w : Word) : Expr := w.foldr Expr.or (.constant false)

def mux (s : Expr) (a b : Word) : Word := List.zipWith (Expr.mux s) a b

def bitwise (op : Expr → Expr → Expr) (a b : Word) : Word := List.zipWith op a b

def equal (a b : Word) : Expr := .inv (nonzero (bitwise Expr.xor a b))

/-- Ripple-carry addition, with the carry beyond the output width discarded. -/
def add (a b : Word) (carry : Expr := .constant false) : Word :=
  match a, b with
  | x :: xs, y :: ys =>
    let xy := Expr.xor x y
    Expr.xor xy carry :: add xs ys (.or (.and x y) (.and xy carry))
  | _, _ => []

def sub (a b : Word) : Word := add a (b.map Expr.inv) (.constant true)

end Word

structure Port where
  name : String
  width : Nat
  deriving Repr

/-- A flattened combinational network, with one D expression per Q bit.
    All next-state expressions read the same old state (simultaneous edge). -/
structure Circuit where
  inputs : List Port
  outputs : List Port
  initial : List Bool
  data : Word
  next : Word

def Circuit.observe (c : Circuit) (i q : Nat → Bool) : List Bool :=
  c.data.map (Expr.eval i q)

def Circuit.step (c : Circuit) (i q : Nat → Bool) : List Bool :=
  c.next.map (Expr.eval i q)

def bits (xs : List Bool) : Nat → Bool := fun n => xs.getD n false

end StreamLib.Netlist
