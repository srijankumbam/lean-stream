import StreamLib.Refinement.ProofTools
import StreamLib.Netlist.Gen.SkidLowpower
import StreamLib.Blocks.SkidBuffer

namespace StreamLib.Refinement.SkidLowpower
open StreamLib.Netlist
open StreamLib.SkidBuffer
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.SkidLowpower.cells = #[
  ⟨.logicNot, #[12], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[30], #[], #[], 1, false, false⟩,
  ⟨.logicOr, #[3], #[30], #[], 1, false, false⟩,
  ⟨.logicNot, #[21], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0, 0, 0, 0, 0, 0, 0, 0], #[4, 5, 6, 7, 8, 9, 10, 11], #[3], 8, false, false⟩,
  ⟨.mux, #[30], #[0], #[12], 1, false, false⟩,
  ⟨.logicAnd, #[21], #[31], #[], 1, false, false⟩,
  ⟨.logicAnd, #[3], #[32], #[], 1, false, false⟩,
  ⟨.logicOr, #[34], #[12], #[], 1, false, false⟩,
  ⟨.mux, #[35, 36, 37, 38, 39, 40, 41, 42], #[22, 23, 24, 25, 26, 27, 28, 29], #[30], 8, false, false⟩,
  ⟨.logicAnd, #[45], #[44], #[], 1, false, false⟩,
  ⟨.mux, #[13, 14, 15, 16, 17, 18, 19, 20], #[47, 48, 49, 50, 51, 52, 53, 54], #[46], 8, false, false⟩,
  ⟨.mux, #[21], #[33], #[46], 1, false, false⟩,
  ⟨.mux, #[22, 23, 24, 25, 26, 27, 28, 29], #[4, 5, 6, 7, 8, 9, 10, 11], #[45], 8, false, false⟩,
  ⟨.mux, #[56, 57, 58, 59, 60, 61, 62, 63], #[0, 0, 0, 0, 0, 0, 0, 0], #[2], 8, false, false⟩,
  ⟨.mux, #[64], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[65, 66, 67, 68, 69, 70, 71, 72], #[0, 0, 0, 0, 0, 0, 0, 0], #[46], 8, false, false⟩,
  ⟨.mux, #[43], #[1], #[55], 1, false, false⟩,
  ⟨.mux, #[82, 83, 84, 85, 86, 87, 88, 89], #[0, 0, 0, 0, 0, 0, 0, 0], #[2], 8, false, false⟩,
  ⟨.mux, #[90], #[0], #[2], 1, false, false⟩
] := rfl

def encode (s : RegState 8) : Array Bool := (rawBits s.data ++ [s.valid] ++ rawBits s.heldData ++ [s.heldValid]).toArray

def Related (q : Array Bool) (s : RegState 8) : Prop := q = encode s

theorem initialRelated : Related Gen.SkidLowpower.initial (reg 8 true).init := by unfold Related; decide

theorem observeRelated (q : Array Bool) (s : RegState 8) (v : Bool)
    (d : BitVec 8) (r : Bool) (h : Related q s) :
    (Gen.SkidLowpower.tick (skidInputs false v d r) q).1 =
      skidOutputs ((reg 8 true).bwd s v d r) ((reg 8 true).fwd s v d).1 ((reg 8 true).fwd s v d).2 := by
  subst q
  simp only [tickEval, graphCells]
  simp [Gen.SkidLowpower, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    skidInputs, skidOutputs, encode, rawBits, reg, regNext]
  all_goals grind

theorem stepRelated (q : Array Bool) (s : RegState 8) (v : Bool)
    (d : BitVec 8) (r : Bool) (h : Related q s) :
    Related (Gen.SkidLowpower.tick (skidInputs false v d r) q).2 ((reg 8 true).next s v d r) := by
  subst q
  simp only [Related, tickEval, graphCells]
  simp [Gen.SkidLowpower, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    skidInputs, encode, rawBits, reg, regNext]
  all_goals grind

theorem resetRelated (q : Array Bool) (s : RegState 8) (v : Bool)
    (d : BitVec 8) (r : Bool) (h : Related q s) :
    Related (Gen.SkidLowpower.tick (skidInputs true v d r) q).2 (⟨false, 0, false, 0⟩) := by
  subst q
  simp only [Related, tickEval, graphCells]
  simp [Gen.SkidLowpower, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    skidInputs, encode, rawBits, reg, regNext]
  all_goals grind

end StreamLib.Refinement.SkidLowpower
