import StreamLib.Refinement.ProofTools

namespace StreamLib.Refinement
open StreamLib.Netlist
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem add3 (w : Array Bool) (a0 a1 a2 b0 : Nat) :
    appendWord w (Cell.value ⟨.add, #[a0, a1, a2], #[b0], #[], 3, false, false⟩ w) 3 =
      w ++ #[w[a0]! != w[b0]!, w[a1]! != (w[a0]! && w[b0]!), w[a2]! != (w[a0]! && w[a1]! && w[b0]!)] := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[b0]! = x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem sub3 (w : Array Bool) (a0 a1 a2 b0 : Nat) :
    appendWord w (Cell.value ⟨.sub, #[a0, a1, a2], #[b0], #[], 3, false, false⟩ w) 3 =
      w ++ #[w[a0]! != w[b0]!, w[a1]! != (!w[a0]! && w[b0]!), w[a2]! != (!w[a0]! && !w[a1]! && w[b0]!)] := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[b0]! = x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem logicNot3 (w : Array Bool) (a0 a1 a2 : Nat) :
    appendWord w (Cell.value ⟨.logicNot, #[a0, a1, a2], #[], #[], 1, false, false⟩ w) 1 =
      w.push (!(w[a0]! || w[a1]! || w[a2]!)) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  cases x0 <;> cases x1 <;> cases x2 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem add5 (w : Array Bool) (a0 a1 a2 a3 a4 b0 : Nat) :
    appendWord w (Cell.value ⟨.add, #[a0, a1, a2, a3, a4], #[b0], #[], 5, false, false⟩ w) 5 =
      w ++ #[w[a0]! != w[b0]!, w[a1]! != (w[a0]! && w[b0]!), w[a2]! != (w[a0]! && w[a1]! && w[b0]!), w[a3]! != (w[a0]! && w[a1]! && w[a2]! && w[b0]!), w[a4]! != (w[a0]! && w[a1]! && w[a2]! && w[a3]! && w[b0]!)] := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[a3]! = x3
  generalize h4 : w[a4]! = x4
  generalize h5 : w[b0]! = x5
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, h4, h5, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem sub5 (w : Array Bool) (a0 a1 a2 a3 a4 b0 : Nat) :
    appendWord w (Cell.value ⟨.sub, #[a0, a1, a2, a3, a4], #[b0], #[], 5, false, false⟩ w) 5 =
      w ++ #[w[a0]! != w[b0]!, w[a1]! != (!w[a0]! && w[b0]!), w[a2]! != (!w[a0]! && !w[a1]! && w[b0]!), w[a3]! != (!w[a0]! && !w[a1]! && !w[a2]! && w[b0]!), w[a4]! != (!w[a0]! && !w[a1]! && !w[a2]! && !w[a3]! && w[b0]!)] := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[a3]! = x3
  generalize h4 : w[a4]! = x4
  generalize h5 : w[b0]! = x5
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, h4, h5, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem logicNot5 (w : Array Bool) (a0 a1 a2 a3 a4 : Nat) :
    appendWord w (Cell.value ⟨.logicNot, #[a0, a1, a2, a3, a4], #[], #[], 1, false, false⟩ w) 1 =
      w.push (!(w[a0]! || w[a1]! || w[a2]! || w[a3]! || w[a4]!)) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[a3]! = x3
  generalize h4 : w[a4]! = x4
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, h4, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem eq3x1 (w : Array Bool) (a0 a1 a2 b0 : Nat) :
    appendWord w (Cell.value ⟨.eq, #[a0, a1, a2], #[b0], #[], 1, false, false⟩ w) 1 =
      w.push ((w[a0]! == w[b0]!) && !w[a1]! && !w[a2]!) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[b0]! = x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem eq3x2 (w : Array Bool) (a0 a1 a2 b0 b1 : Nat) :
    appendWord w (Cell.value ⟨.eq, #[a0, a1, a2], #[b0, b1], #[], 1, false, false⟩ w) 1 =
      w.push ((w[a0]! == w[b0]!) && (w[a1]! == w[b1]!) && !w[a2]!) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[b0]! = x3
  generalize h4 : w[b1]! = x4
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, h4, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem eq5x1 (w : Array Bool) (a0 a1 a2 a3 a4 b0 : Nat) :
    appendWord w (Cell.value ⟨.eq, #[a0, a1, a2, a3, a4], #[b0], #[], 1, false, false⟩ w) 1 =
      w.push ((w[a0]! == w[b0]!) && !w[a1]! && !w[a2]! && !w[a3]! && !w[a4]!) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[a3]! = x3
  generalize h4 : w[a4]! = x4
  generalize h5 : w[b0]! = x5
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, h4, h5, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem eq5x4 (w : Array Bool) (a0 a1 a2 a3 a4 b0 b1 b2 b3 : Nat) :
    appendWord w (Cell.value ⟨.eq, #[a0, a1, a2, a3, a4], #[b0, b1, b2, b3], #[], 1, false, false⟩ w) 1 =
      w.push ((w[a0]! == w[b0]!) && (w[a1]! == w[b1]!) && (w[a2]! == w[b2]!) && (w[a3]! == w[b3]!) && !w[a4]!) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[a3]! = x3
  generalize h4 : w[a4]! = x4
  generalize h5 : w[b0]! = x5
  generalize h6 : w[b1]! = x6
  generalize h7 : w[b2]! = x7
  generalize h8 : w[b3]! = x8
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> cases x7 <;> cases x8 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, h4, h5, h6, h7, h8, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem eq2x2 (w : Array Bool) (a0 a1 b0 b1 : Nat) :
    appendWord w (Cell.value ⟨.eq, #[a0, a1], #[b0, b1], #[], 1, false, false⟩ w) 1 =
      w.push ((w[a0]! == w[b0]!) && (w[a1]! == w[b1]!)) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[b0]! = x2
  generalize h3 : w[b1]! = x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem eq4x1 (w : Array Bool) (a0 a1 a2 a3 b0 : Nat) :
    appendWord w (Cell.value ⟨.eq, #[a0, a1, a2, a3], #[b0], #[], 1, false, false⟩ w) 1 =
      w.push ((w[a0]! == w[b0]!) && !w[a1]! && !w[a2]! && !w[a3]!) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[a3]! = x3
  generalize h4 : w[b0]! = x4
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, h4, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem eq4x2 (w : Array Bool) (a0 a1 a2 a3 b0 b1 : Nat) :
    appendWord w (Cell.value ⟨.eq, #[a0, a1, a2, a3], #[b0, b1], #[], 1, false, false⟩ w) 1 =
      w.push ((w[a0]! == w[b0]!) && (w[a1]! == w[b1]!) && !w[a2]! && !w[a3]!) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[a3]! = x3
  generalize h4 : w[b0]! = x4
  generalize h5 : w[b1]! = x5
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, h4, h5, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem eq4x3 (w : Array Bool) (a0 a1 a2 a3 b0 b1 b2 : Nat) :
    appendWord w (Cell.value ⟨.eq, #[a0, a1, a2, a3], #[b0, b1, b2], #[], 1, false, false⟩ w) 1 =
      w.push ((w[a0]! == w[b0]!) && (w[a1]! == w[b1]!) && (w[a2]! == w[b2]!) && !w[a3]!) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[a3]! = x3
  generalize h4 : w[b0]! = x4
  generalize h5 : w[b1]! = x5
  generalize h6 : w[b2]! = x6
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, h4, h5, h6, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

theorem eq4x4 (w : Array Bool) (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    appendWord w (Cell.value ⟨.eq, #[a0, a1, a2, a3], #[b0, b1, b2, b3], #[], 1, false, false⟩ w) 1 =
      w.push ((w[a0]! == w[b0]!) && (w[a1]! == w[b1]!) && (w[a2]! == w[b2]!) && (w[a3]! == w[b3]!)) := by
  generalize h0 : w[a0]! = x0
  generalize h1 : w[a1]! = x1
  generalize h2 : w[a2]! = x2
  generalize h3 : w[a3]! = x3
  generalize h4 : w[b0]! = x4
  generalize h5 : w[b1]! = x5
  generalize h6 : w[b2]! = x6
  generalize h7 : w[b3]! = x7
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> cases x7 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    signedValue, encodeInt, flag, h0, h1, h2, h3, h4, h5, h6, h7, Nat.testBit, Array.push_eq_append, Array.append_assoc, -Array.append_singleton]

end StreamLib.Refinement
