import StreamLib.Netlist.Graph
import StreamLib.Blocks.AxisRegister
import Std.Tactic.BVDecide
namespace StreamLib.Refinement
open StreamLib.Netlist
set_option linter.unusedSimpArgs false
theorem readWordFold (w : Array Bool) (rs : Array Nat) :
    readWord w rs = (List.range rs.size).foldl (fun acc k =>
      acc ||| (if w[rs[k]!]! then 1 <<< k else 0)) 0 := by
  unfold readWord
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have h (k acc : Nat) : (if w[rs[k]!]! then pure (ForInStep.yield (acc ||| 1 <<< k))
    else pure (ForInStep.yield acc) : Id (ForInStep Nat)) =
      pure (.yield (acc ||| (if w[rs[k]!]! then 1 <<< k else 0))) := by
    split <;> simp_all
  simp [h, List.forIn_pure_yield_eq_foldl, List.range_eq_range', Std.Legacy.Range.size]
theorem appendWordFold (w : Array Bool) (v n : Nat) :
    appendWord w v n = (List.range n).foldl (fun a k => a.push (v.testBit k)) w := by
  simp [appendWord, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, List.range_eq_range']
theorem tickFold (g : Graph) (i q : Array Bool) :
    g.tick i q =
    let wires := g.cells.toList.foldl (fun w c => appendWord w (c.value w) c.width)
      (#[false,true] ++ i ++ q)
    (g.data.map (fun k => wires[k]!), g.next.map (fun k => wires[k]!)) := by
  simp [Graph.tick, ← Array.foldl_toList]

theorem testBitIte (b : Bool) (n m k : Nat) :
    (if b then n else m).testBit k = if b then n.testBit k else m.testBit k := by
  cases b <;> rfl

theorem testBitFlag (b : Bool) (n k : Nat) :
    (if b then n else 0).testBit k = (b && n.testBit k) := by
  cases b <;> simp

theorem flagEqZero (b : Bool) : ((if b then 1 else 0 : Nat) == 0) = !b := by
  cases b <;> decide

theorem flagNeZero (b : Bool) : ((if b then 1 else 0 : Nat) != 0) = b := by
  cases b <;> decide

theorem flagMod (b : Bool) (n : Nat) : (if b then 1 else 0 : Nat) % (2 ^ (n+1)) = if b then 1 else 0 := by
  cases b <;> simp [Nat.mod_eq_of_lt, Nat.one_lt_two_pow]

theorem flagBit (b : Bool) : (if b then 1 else 0 : Nat).testBit 0 = b := by
  cases b <;> decide

/-- Reduce the actual graph interpreter using its fold equations, then reason
    about Boolean control signals and bit projections. -/
macro "graph_simp" : tactic =>
  `(tactic| simp [tickFold, readWordFold, appendWordFold, Cell.value,
     List.range_eq_range', List.range', signedValue, encodeInt, flag,
     Nat.testBit_mod_two_pow, Nat.testBit_or, testBitFlag, testBitIte,
     flagEqZero, flagNeZero, flagMod, flagBit, -Nat.testBit_zero])

def payloadBits (d : BitVec 9) : List Bool :=
  [d.getLsbD 1, d.getLsbD 2, d.getLsbD 3, d.getLsbD 4, d.getLsbD 5,
   d.getLsbD 6, d.getLsbD 7, d.getLsbD 8]

def axisInputs (rst v : Bool) (d : BitVec 9) (r : Bool) (side : BitVec 18) : Array Bool :=
  ([rst] ++ payloadBits d ++ [side.getLsbD 0, v, d.getLsbD 0] ++
    (List.range 17).map (fun i => side.getLsbD (i+1)) ++ [r]).toArray

def axisOutputs (ready valid : Bool) (data : BitVec 9) : Array Bool :=
  ([ready] ++ payloadBits data ++ [true, valid, data.getLsbD 0] ++ List.replicate 17 false).toArray

def simpleEncode (s : AxisRegister.SimpleState 8) : Array Bool :=
  ([s.ready] ++ payloadBits s.data ++ [s.valid, s.data.getLsbD 0]).toArray


/-- A list recursion preserves sharing across the graph evaluation. -/
def evalCells : List Cell → Array Bool → Array Bool
  | [], w => w
  | c :: cs, w => evalCells cs (appendWord w (c.value w) c.width)

theorem evalCells_eq (cs : List Cell) (w : Array Bool) :
    evalCells cs w = cs.foldl (fun w c => appendWord w (c.value w) c.width) w := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih => simp [evalCells, ih, List.foldl]

theorem tickEval (g : Graph) (i q : Array Bool) :
    g.tick i q =
    let w := evalCells g.cells.toList (#[false,true] ++ i ++ q)
    (g.data.map (fun k => w[k]!), g.next.map (fun k => w[k]!)) := by
  rw [tickFold, evalCells_eq]

theorem mux1 (w : Array Bool) (a b s : Nat) :
    appendWord w (Cell.value ⟨.mux, #[a], #[b], #[s], 1, false, false⟩ w) 1 =
      w.push (if w[s]! then w[b]! else w[a]!) := by
  generalize h1 : w[a]! = x
  generalize h2 : w[b]! = y
  generalize h3 : w[s]! = z
  simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    h1, h2, h3, -Nat.testBit_zero, flagBit, testBitIte]
  cases x <;> cases y <;> cases z <;> simp


theorem testBitMod256 (x i : Nat) : (x % 256).testBit i = (decide (i < 8) && x.testBit i) :=
  Nat.testBit_mod_two_pow x 8 i

theorem testBitMod512 (x i : Nat) : (x % 512).testBit i = (decide (i < 9) && x.testBit i) :=
  Nat.testBit_mod_two_pow x 9 i

theorem mux8 (w : Array Bool) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 s : Nat) :
    appendWord w (Cell.value ⟨.mux, #[a0, a1, a2, a3, a4, a5, a6, a7], #[b0, b1, b2, b3, b4, b5, b6, b7], #[s], 8, false, false⟩ w) 8 =
      w ++ #[if w[s]! then w[b0]! else w[a0]!, if w[s]! then w[b1]! else w[a1]!, if w[s]! then w[b2]! else w[a2]!, if w[s]! then w[b3]! else w[a3]!, if w[s]! then w[b4]! else w[a4]!, if w[s]! then w[b5]! else w[a5]!, if w[s]! then w[b6]! else w[a6]!, if w[s]! then w[b7]! else w[a7]!] := by
  generalize h : w[s]! = z
  cases z <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    h, testBitMod256, testBitMod512, Nat.testBit_or, testBitFlag, -Nat.testBit_zero, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]
  all_goals simp [Nat.testBit]

theorem mux9 (w : Array Bool) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 s : Nat) :
    appendWord w (Cell.value ⟨.mux, #[a0, a1, a2, a3, a4, a5, a6, a7, a8], #[b0, b1, b2, b3, b4, b5, b6, b7, b8], #[s], 9, false, false⟩ w) 9 =
      w ++ #[if w[s]! then w[b0]! else w[a0]!, if w[s]! then w[b1]! else w[a1]!, if w[s]! then w[b2]! else w[a2]!, if w[s]! then w[b3]! else w[a3]!, if w[s]! then w[b4]! else w[a4]!, if w[s]! then w[b5]! else w[a5]!, if w[s]! then w[b6]! else w[a6]!, if w[s]! then w[b7]! else w[a7]!, if w[s]! then w[b8]! else w[a8]!] := by
  generalize h : w[s]! = z
  cases z <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    h, testBitMod256, testBitMod512, Nat.testBit_or, testBitFlag, -Nat.testBit_zero, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]
  all_goals simp [Nat.testBit]

theorem logicNot1 (w : Array Bool) (a : Nat) :
    appendWord w (Cell.value ⟨.logicNot, #[a], #[], #[], 1, false, false⟩ w) 1 =
      w.push (!w[a]!) := by
  generalize h : w[a]! = x
  cases x <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range', flag, h]

theorem logicAnd1 (w : Array Bool) (a b : Nat) :
    appendWord w (Cell.value ⟨.logicAnd, #[a], #[b], #[], 1, false, false⟩ w) 1 =
      w.push (w[a]! && w[b]!) := by
  generalize h1 : w[a]! = x
  generalize h2 : w[b]! = y
  cases x <;> cases y <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range', flag, h1, h2]

theorem logicOr1 (w : Array Bool) (a b : Nat) :
    appendWord w (Cell.value ⟨.logicOr, #[a], #[b], #[], 1, false, false⟩ w) 1 =
      w.push (w[a]! || w[b]!) := by
  generalize h1 : w[a]! = x
  generalize h2 : w[b]! = y
  cases x <;> cases y <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range', flag, h1, h2]

def skidEncode (s : AxisRegister.State 8) : Array Bool :=
  ([s.ready] ++ payloadBits s.data ++ [s.valid, s.data.getLsbD 0] ++
    payloadBits s.tempData ++ [s.tempValid, s.tempData.getLsbD 0]).toArray

def rawBits (d : BitVec 8) : List Bool :=
  [d.getLsbD 0, d.getLsbD 1, d.getLsbD 2, d.getLsbD 3,
   d.getLsbD 4, d.getLsbD 5, d.getLsbD 6, d.getLsbD 7]

def skidInputs (rst v : Bool) (d : BitVec 8) (r : Bool) : Array Bool :=
  ([rst,v] ++ rawBits d ++ [r]).toArray

def skidOutputs (ready valid : Bool) (d : BitVec 8) : Array Bool :=
  ([ready,valid] ++ rawBits d).toArray

theorem iteReady {w : Nat} (b : Bool) (x y : AxisRegister.State w) :
    (if b then x else y).ready = (if b then x.ready else y.ready) := by cases b <;> rfl

theorem iteValid {w : Nat} (b : Bool) (x y : AxisRegister.State w) :
    (if b then x else y).valid = (if b then x.valid else y.valid) := by cases b <;> rfl

theorem iteData {w : Nat} (b : Bool) (x y : AxisRegister.State w) :
    (if b then x else y).data = (if b then x.data else y.data) := by cases b <;> rfl

theorem iteTempValid {w : Nat} (b : Bool) (x y : AxisRegister.State w) :
    (if b then x else y).tempValid = (if b then x.tempValid else y.tempValid) := by cases b <;> rfl

theorem iteTempData {w : Nat} (b : Bool) (x y : AxisRegister.State w) :
    (if b then x else y).tempData = (if b then x.tempData else y.tempData) := by cases b <;> rfl

theorem iteBit {w : Nat} (b : Bool) (x y : BitVec w) (i : Nat) :
    (if b then x else y).getLsbD i = (if b then x.getLsbD i else y.getLsbD i) := by cases b <;> rfl


theorem testBitMod4 (x i : Nat) : (x % 4).testBit i = (decide (i < 2) && x.testBit i) :=
  Nat.testBit_mod_two_pow x 2 i

theorem mux2 (w : Array Bool) (a0 b0 a1 b1 s : Nat) :
    appendWord w (Cell.value ⟨.mux, #[a0, a1], #[b0, b1], #[s], 2, false, false⟩ w) 2 =
      w ++ #[if w[s]! then w[b0]! else w[a0]!, if w[s]! then w[b1]! else w[a1]!] := by
  generalize h : w[s]! = z
  cases z <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    h, testBitMod4, Nat.testBit_or, testBitFlag, -Nat.testBit_zero, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]
  all_goals simp [Nat.testBit]

theorem testBitMod8 (x i : Nat) : (x % 8).testBit i = (decide (i < 3) && x.testBit i) :=
  Nat.testBit_mod_two_pow x 3 i

theorem mux3 (w : Array Bool) (a0 b0 a1 b1 a2 b2 s : Nat) :
    appendWord w (Cell.value ⟨.mux, #[a0, a1, a2], #[b0, b1, b2], #[s], 3, false, false⟩ w) 3 =
      w ++ #[if w[s]! then w[b0]! else w[a0]!, if w[s]! then w[b1]! else w[a1]!, if w[s]! then w[b2]! else w[a2]!] := by
  generalize h : w[s]! = z
  cases z <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    h, testBitMod8, Nat.testBit_or, testBitFlag, -Nat.testBit_zero, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]
  all_goals simp [Nat.testBit]

theorem testBitMod32 (x i : Nat) : (x % 32).testBit i = (decide (i < 5) && x.testBit i) :=
  Nat.testBit_mod_two_pow x 5 i

theorem mux5 (w : Array Bool) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 s : Nat) :
    appendWord w (Cell.value ⟨.mux, #[a0, a1, a2, a3, a4], #[b0, b1, b2, b3, b4], #[s], 5, false, false⟩ w) 5 =
      w ++ #[if w[s]! then w[b0]! else w[a0]!, if w[s]! then w[b1]! else w[a1]!, if w[s]! then w[b2]! else w[a2]!, if w[s]! then w[b3]! else w[a3]!, if w[s]! then w[b4]! else w[a4]!] := by
  generalize h : w[s]! = z
  cases z <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    h, testBitMod32, Nat.testBit_or, testBitFlag, -Nat.testBit_zero, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]
  all_goals simp [Nat.testBit]

theorem invert1 (w : Array Bool) (a : Nat) :
    appendWord w (Cell.value ⟨.inv, #[a], #[], #[], 1, false, false⟩ w) 1 = w.push (!w[a]!) := by
  generalize h : w[a]! = x
  cases x <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range', signedValue, encodeInt, h, Nat.testBit]

theorem testBitShiftRight (x n i : Nat) : (x >>> n).testBit i = x.testBit (n+i) := by
  rw [Nat.testBit_shiftRight]


theorem pmux2 (w : Array Bool) (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5 a6 b6 c6 a7 b7 c7 a8 b8 c8 s0 s1 : Nat) :
    appendWord w (Cell.value ⟨.pmux, #[a0, a1, a2, a3, a4, a5, a6, a7, a8], #[b0, b1, b2, b3, b4, b5, b6, b7, b8, c0, c1, c2, c3, c4, c5, c6, c7, c8], #[s0,s1], 9, false, false⟩ w) 9 =
      w ++ #[if w[s0]! then (if w[s1]! then false else w[b0]!) else if w[s1]! then w[c0]! else w[a0]!, if w[s0]! then (if w[s1]! then false else w[b1]!) else if w[s1]! then w[c1]! else w[a1]!, if w[s0]! then (if w[s1]! then false else w[b2]!) else if w[s1]! then w[c2]! else w[a2]!, if w[s0]! then (if w[s1]! then false else w[b3]!) else if w[s1]! then w[c3]! else w[a3]!, if w[s0]! then (if w[s1]! then false else w[b4]!) else if w[s1]! then w[c4]! else w[a4]!, if w[s0]! then (if w[s1]! then false else w[b5]!) else if w[s1]! then w[c5]! else w[a5]!, if w[s0]! then (if w[s1]! then false else w[b6]!) else if w[s1]! then w[c6]! else w[a6]!, if w[s0]! then (if w[s1]! then false else w[b7]!) else if w[s1]! then w[c7]! else w[a7]!, if w[s0]! then (if w[s1]! then false else w[b8]!) else if w[s1]! then w[c8]! else w[a8]!] := by
  generalize h0 : w[s0]! = x
  generalize h1 : w[s1]! = y
  cases x <;> cases y <;>
    simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
      parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', h0, h1,
      testBitMod512, testBitShiftRight, Nat.testBit_or, testBitFlag,
      Array.push_eq_append, Array.append_assoc, -Array.append_singleton, -Nat.testBit_zero]
  all_goals simp [show Nat.testBit 3 0 = true by decide, show Nat.testBit 3 1 = true by decide,
    show Nat.testBit 2 0 = false by decide, show Nat.testBit 2 1 = true by decide,
    show Nat.testBit 1 0 = true by decide, show Nat.testBit 1 1 = false by decide,
    testBitMod512, testBitShiftRight, Nat.testBit_or, testBitFlag, -Nat.testBit_zero]
  all_goals simp [Nat.testBit]



theorem add2 (w : Array Bool) (a0 a1 b : Nat) :
    appendWord w (Cell.value ⟨.add, #[a0,a1], #[b], #[], 2, false, false⟩ w) 2 =
      w ++ #[w[a0]! != w[b]!, w[a1]! != (w[a0]! && w[b]!)] := by
  generalize h0 : w[a0]! = x
  generalize h1 : w[a1]! = y
  generalize hb : w[b]! = z
  cases x <;> cases y <;> cases z <;> simp [appendWordFold, Cell.value, readWordFold,
    List.range_eq_range', List.range', signedValue, encodeInt, h0, h1, hb, Nat.testBit,
    Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem sub2 (w : Array Bool) (a0 a1 b : Nat) :
    appendWord w (Cell.value ⟨.sub, #[a0,a1], #[b], #[], 2, false, false⟩ w) 2 =
      w ++ #[w[a0]! != w[b]!, w[a1]! != (!w[a0]! && w[b]!)] := by
  generalize h0 : w[a0]! = x
  generalize h1 : w[a1]! = y
  generalize hb : w[b]! = z
  cases x <;> cases y <;> cases z <;> simp [appendWordFold, Cell.value, readWordFold,
    List.range_eq_range', List.range', signedValue, encodeInt, h0, h1, hb, Nat.testBit,
    Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem eq2 (w : Array Bool) (a0 a1 b : Nat) :
    appendWord w (Cell.value ⟨.eq, #[a0,a1], #[b], #[], 1, false, false⟩ w) 1 =
      w.push ((w[a0]! == w[b]!) && !w[a1]!) := by
  generalize h0 : w[a0]! = x
  generalize h1 : w[a1]! = y
  generalize hb : w[b]! = z
  cases x <;> cases y <;> cases z <;> simp [appendWordFold, Cell.value, readWordFold,
    List.range_eq_range', List.range', signedValue, flag, h0, h1, hb, Nat.testBit]

theorem logicNot2 (w : Array Bool) (a0 a1 : Nat) :
    appendWord w (Cell.value ⟨.logicNot, #[a0,a1], #[], #[], 1, false, false⟩ w) 1 =
      w.push (!(w[a0]! || w[a1]!)) := by
  generalize h0 : w[a0]! = x
  generalize h1 : w[a1]! = y
  cases x <;> cases y <;> simp [appendWordFold, Cell.value, readWordFold,
    List.range_eq_range', List.range', flag, h0, h1, Nat.testBit]

end StreamLib.Refinement