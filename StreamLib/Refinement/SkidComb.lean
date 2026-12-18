import StreamLib.Refinement.ProofTools
import StreamLib.Netlist.Gen.SkidComb
import StreamLib.Blocks.SkidBuffer

namespace StreamLib.Refinement.SkidComb
open StreamLib.Netlist
open StreamLib.SkidBuffer
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.SkidComb.cells = #[
  ⟨.logicNot, #[12], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[21], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[2], #[], #[], 1, false, false⟩,
  ⟨.logicOr, #[3], #[21], #[], 1, false, false⟩,
  ⟨.mux, #[4, 5, 6, 7, 8, 9, 10, 11], #[13, 14, 15, 16, 17, 18, 19, 20], #[21], 8, false, false⟩,
  ⟨.mux, #[21], #[0], #[12], 1, false, false⟩,
  ⟨.logicAnd, #[3], #[23], #[], 1, false, false⟩,
  ⟨.logicAnd, #[24], #[25], #[], 1, false, false⟩,
  ⟨.logicAnd, #[36], #[22], #[], 1, false, false⟩,
  ⟨.logicAnd, #[35], #[37], #[], 1, false, false⟩,
  ⟨.mux, #[34], #[1], #[38], 1, false, false⟩,
  ⟨.mux, #[39], #[0], #[2], 1, false, false⟩
] := rfl

def encode (s : CombState 8) : Array Bool := (rawBits s.heldData ++ [s.heldValid]).toArray

def Related (q : Array Bool) (s : CombState 8) : Prop := q = encode s

theorem initialRelated : Related Gen.SkidComb.initial (comb 8 false).init := by unfold Related; decide

theorem observeRelated (q : Array Bool) (s : CombState 8) (v : Bool)
    (d : BitVec 8) (r : Bool) (h : Related q s) :
    (Gen.SkidComb.tick (skidInputs false v d r) q).1 =
      skidOutputs ((comb 8 false).bwd s v d r) ((comb 8 false).fwd s v d).1 ((comb 8 false).fwd s v d).2 := by
  subst q
  simp only [tickEval, graphCells]
  simp [Gen.SkidComb, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    skidInputs, skidOutputs, encode, rawBits, comb, combFwd, combNext]
  all_goals grind

theorem stepRelated (q : Array Bool) (s : CombState 8) (v : Bool)
    (d : BitVec 8) (r : Bool) (h : Related q s) :
    Related (Gen.SkidComb.tick (skidInputs false v d r) q).2 ((comb 8 false).next s v d r) := by
  subst q
  simp only [Related, tickEval, graphCells]
  simp [Gen.SkidComb, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    skidInputs, encode, rawBits, comb, combFwd, combNext]
  all_goals grind

theorem resetRelated (q : Array Bool) (s : CombState 8) (v : Bool)
    (d : BitVec 8) (r : Bool) (h : Related q s) :
    Related (Gen.SkidComb.tick (skidInputs true v d r) q).2 ({ combNext false s v d r with heldValid := false }) := by
  subst q
  simp only [Related, tickEval, graphCells]
  simp [Gen.SkidComb, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    skidInputs, encode, rawBits, comb, combFwd, combNext]
  all_goals grind

end StreamLib.Refinement.SkidComb
