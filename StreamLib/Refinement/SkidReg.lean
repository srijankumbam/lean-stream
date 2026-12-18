import StreamLib.Refinement.ProofTools
import StreamLib.Netlist.Gen.SkidReg
import StreamLib.Blocks.SkidBuffer

namespace StreamLib.Refinement.SkidReg
open StreamLib.Netlist
open StreamLib.SkidBuffer
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.SkidReg.cells = #[
  ⟨.logicNot, #[12], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[30], #[], #[], 1, false, false⟩,
  ⟨.logicOr, #[3], #[30], #[], 1, false, false⟩,
  ⟨.logicNot, #[21], #[], #[], 1, false, false⟩,
  ⟨.mux, #[4, 5, 6, 7, 8, 9, 10, 11], #[22, 23, 24, 25, 26, 27, 28, 29], #[30], 8, false, false⟩,
  ⟨.mux, #[30], #[0], #[12], 1, false, false⟩,
  ⟨.logicAnd, #[3], #[32], #[], 1, false, false⟩,
  ⟨.logicAnd, #[21], #[31], #[], 1, false, false⟩,
  ⟨.logicOr, #[34], #[12], #[], 1, false, false⟩,
  ⟨.logicAnd, #[44], #[45], #[], 1, false, false⟩,
  ⟨.mux, #[13, 14, 15, 16, 17, 18, 19, 20], #[35, 36, 37, 38, 39, 40, 41, 42], #[46], 8, false, false⟩,
  ⟨.mux, #[21], #[33], #[46], 1, false, false⟩,
  ⟨.mux, #[56], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[43], #[1], #[47], 1, false, false⟩,
  ⟨.mux, #[58], #[0], #[2], 1, false, false⟩
] := rfl

def encode (s : RegState 8) : Array Bool := (rawBits s.data ++ [s.valid] ++ rawBits s.heldData ++ [s.heldValid]).toArray

def Related (q : Array Bool) (s : RegState 8) : Prop := q = encode s

theorem initialRelated : Related Gen.SkidReg.initial (reg 8 false).init := by unfold Related; decide

theorem observeRelated (q : Array Bool) (s : RegState 8) (v : Bool)
    (d : BitVec 8) (r : Bool) (h : Related q s) :
    (Gen.SkidReg.tick (skidInputs false v d r) q).1 =
      skidOutputs ((reg 8 false).bwd s v d r) ((reg 8 false).fwd s v d).1 ((reg 8 false).fwd s v d).2 := by
  subst q
  simp only [tickEval, graphCells]
  simp [Gen.SkidReg, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    skidInputs, skidOutputs, encode, rawBits, reg, regNext]
  all_goals grind

theorem stepRelated (q : Array Bool) (s : RegState 8) (v : Bool)
    (d : BitVec 8) (r : Bool) (h : Related q s) :
    Related (Gen.SkidReg.tick (skidInputs false v d r) q).2 ((reg 8 false).next s v d r) := by
  subst q
  simp only [Related, tickEval, graphCells]
  simp [Gen.SkidReg, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    skidInputs, encode, rawBits, reg, regNext]
  all_goals grind

theorem resetRelated (q : Array Bool) (s : RegState 8) (v : Bool)
    (d : BitVec 8) (r : Bool) (h : Related q s) :
    Related (Gen.SkidReg.tick (skidInputs true v d r) q).2 ({ regNext false s v d r with heldValid := false, valid := false }) := by
  subst q
  simp only [Related, tickEval, graphCells]
  simp [Gen.SkidReg, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    skidInputs, encode, rawBits, reg, regNext]
  all_goals grind

end StreamLib.Refinement.SkidReg
