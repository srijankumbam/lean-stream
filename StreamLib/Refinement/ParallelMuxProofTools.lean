import StreamLib.Refinement.ProofTools

namespace StreamLib.Refinement
open StreamLib.Netlist
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem parallelMux4Select0 (a b : Nat) : parallelMux a b 0 9 4 = a := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select1 (a b : Nat) : parallelMux a b 1 9 4 = (b >>> 0) % 512 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select2 (a b : Nat) : parallelMux a b 2 9 4 = (b >>> 9) % 512 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select3 (a b : Nat) : parallelMux a b 3 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select4 (a b : Nat) : parallelMux a b 4 9 4 = (b >>> 18) % 512 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select5 (a b : Nat) : parallelMux a b 5 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select6 (a b : Nat) : parallelMux a b 6 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select7 (a b : Nat) : parallelMux a b 7 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select8 (a b : Nat) : parallelMux a b 8 9 4 = (b >>> 27) % 512 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select9 (a b : Nat) : parallelMux a b 9 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select10 (a b : Nat) : parallelMux a b 10 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select11 (a b : Nat) : parallelMux a b 11 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select12 (a b : Nat) : parallelMux a b 12 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select13 (a b : Nat) : parallelMux a b 13 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select14 (a b : Nat) : parallelMux a b 14 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem parallelMux4Select15 (a b : Nat) : parallelMux a b 15 9 4 = 0 := by
  simp [parallelMux, Std.Legacy.Range.forIn_eq_forIn_range', List.range', Nat.testBit]

theorem pmux4 (w : Array Bool) (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0_0 b0_1 b0_2 b0_3 b0_4 b0_5 b0_6 b0_7 b0_8 b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 b1_6 b1_7 b1_8 b2_0 b2_1 b2_2 b2_3 b2_4 b2_5 b2_6 b2_7 b2_8 b3_0 b3_1 b3_2 b3_3 b3_4 b3_5 b3_6 b3_7 b3_8 s0 s1 s2 s3 : Nat) :
    appendWord w (Cell.value ⟨.pmux, #[a0, a1, a2, a3, a4, a5, a6, a7, a8], #[b0_0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6, b0_7, b0_8, b1_0, b1_1, b1_2, b1_3, b1_4, b1_5, b1_6, b1_7, b1_8, b2_0, b2_1, b2_2, b2_3, b2_4, b2_5, b2_6, b2_7, b2_8, b3_0, b3_1, b3_2, b3_3, b3_4, b3_5, b3_6, b3_7, b3_8], #[s0, s1, s2, s3], 9, false, false⟩ w) 9 =
      w ++ #[if w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[b0_0]! else if !w[s0]! && w[s1]! && !w[s2]! && !w[s3]! then w[b1_0]! else if !w[s0]! && !w[s1]! && w[s2]! && !w[s3]! then w[b2_0]! else if !w[s0]! && !w[s1]! && !w[s2]! && w[s3]! then w[b3_0]! else if !w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[a0]! else false,
        if w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[b0_1]! else if !w[s0]! && w[s1]! && !w[s2]! && !w[s3]! then w[b1_1]! else if !w[s0]! && !w[s1]! && w[s2]! && !w[s3]! then w[b2_1]! else if !w[s0]! && !w[s1]! && !w[s2]! && w[s3]! then w[b3_1]! else if !w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[a1]! else false,
        if w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[b0_2]! else if !w[s0]! && w[s1]! && !w[s2]! && !w[s3]! then w[b1_2]! else if !w[s0]! && !w[s1]! && w[s2]! && !w[s3]! then w[b2_2]! else if !w[s0]! && !w[s1]! && !w[s2]! && w[s3]! then w[b3_2]! else if !w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[a2]! else false,
        if w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[b0_3]! else if !w[s0]! && w[s1]! && !w[s2]! && !w[s3]! then w[b1_3]! else if !w[s0]! && !w[s1]! && w[s2]! && !w[s3]! then w[b2_3]! else if !w[s0]! && !w[s1]! && !w[s2]! && w[s3]! then w[b3_3]! else if !w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[a3]! else false,
        if w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[b0_4]! else if !w[s0]! && w[s1]! && !w[s2]! && !w[s3]! then w[b1_4]! else if !w[s0]! && !w[s1]! && w[s2]! && !w[s3]! then w[b2_4]! else if !w[s0]! && !w[s1]! && !w[s2]! && w[s3]! then w[b3_4]! else if !w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[a4]! else false,
        if w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[b0_5]! else if !w[s0]! && w[s1]! && !w[s2]! && !w[s3]! then w[b1_5]! else if !w[s0]! && !w[s1]! && w[s2]! && !w[s3]! then w[b2_5]! else if !w[s0]! && !w[s1]! && !w[s2]! && w[s3]! then w[b3_5]! else if !w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[a5]! else false,
        if w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[b0_6]! else if !w[s0]! && w[s1]! && !w[s2]! && !w[s3]! then w[b1_6]! else if !w[s0]! && !w[s1]! && w[s2]! && !w[s3]! then w[b2_6]! else if !w[s0]! && !w[s1]! && !w[s2]! && w[s3]! then w[b3_6]! else if !w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[a6]! else false,
        if w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[b0_7]! else if !w[s0]! && w[s1]! && !w[s2]! && !w[s3]! then w[b1_7]! else if !w[s0]! && !w[s1]! && w[s2]! && !w[s3]! then w[b2_7]! else if !w[s0]! && !w[s1]! && !w[s2]! && w[s3]! then w[b3_7]! else if !w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[a7]! else false,
        if w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[b0_8]! else if !w[s0]! && w[s1]! && !w[s2]! && !w[s3]! then w[b1_8]! else if !w[s0]! && !w[s1]! && w[s2]! && !w[s3]! then w[b2_8]! else if !w[s0]! && !w[s1]! && !w[s2]! && w[s3]! then w[b3_8]! else if !w[s0]! && !w[s1]! && !w[s2]! && !w[s3]! then w[a8]! else false] := by
  generalize h0 : w[s0]! = x0
  generalize h1 : w[s1]! = x1
  generalize h2 : w[s2]! = x2
  generalize h3 : w[s3]! = x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> simp [appendWordFold, Cell.value, readWordFold, List.range_eq_range', List.range',
    h0, h1, h2, h3, parallelMux4Select0, parallelMux4Select1, parallelMux4Select2, parallelMux4Select3, parallelMux4Select4, parallelMux4Select5, parallelMux4Select6, parallelMux4Select7, parallelMux4Select8, parallelMux4Select9, parallelMux4Select10, parallelMux4Select11, parallelMux4Select12, parallelMux4Select13, parallelMux4Select14, parallelMux4Select15, testBitMod512, testBitShiftRight,
    Nat.testBit_or, testBitFlag, Array.push_eq_append, Array.append_assoc, -Array.append_singleton, -Nat.testBit_zero]
  all_goals simp [Nat.testBit]

end StreamLib.Refinement
