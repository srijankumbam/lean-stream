import StreamLib.Refinement.ProofTools
import StreamLib.Blocks.AxisPipelineRegister
import StreamLib.Netlist.Gen.Pipeline1

namespace StreamLib.Refinement.Pipeline1
open StreamLib.Netlist
open StreamLib.AxisPipelineRegister
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.Pipeline1.cells = #[
  ⟨.logicNot, #[51], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[12], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[41], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[31], 1, false, false⟩,
  ⟨.mux, #[51], #[0], #[31], 1, false, false⟩,
  ⟨.mux, #[41], #[51], #[31], 1, false, false⟩,
  ⟨.logicOr, #[55], #[54], #[], 1, false, false⟩,
  ⟨.logicOr, #[31], #[55], #[], 1, false, false⟩,
  ⟨.mux, #[56], #[0], #[32], 1, false, false⟩,
  ⟨.logicAnd, #[53], #[59], #[], 1, false, false⟩,
  ⟨.mux, #[42], #[52], #[61], 1, false, false⟩,
  ⟨.mux, #[33, 34, 35, 36, 37, 38, 39, 40], #[43, 44, 45, 46, 47, 48, 49, 50], #[61], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[60], 1, false, false⟩,
  ⟨.mux, #[41], #[12], #[60], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[60], 1, false, false⟩,
  ⟨.mux, #[12], #[51], #[60], 1, false, false⟩,
  ⟨.logicOr, #[31], #[62], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[74], #[32], 1, false, false⟩,
  ⟨.mux, #[0], #[72], #[32], 1, false, false⟩,
  ⟨.mux, #[57], #[75], #[32], 1, false, false⟩,
  ⟨.mux, #[58], #[73], #[32], 1, false, false⟩,
  ⟨.mux, #[79], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[80], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[76], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[52], #[13], #[77], 1, false, false⟩,
  ⟨.mux, #[43, 44, 45, 46, 47, 48, 49, 50], #[3, 4, 5, 6, 7, 8, 9, 10], #[77], 8, false, false⟩,
  ⟨.mux, #[63], #[13], #[78], 1, false, false⟩,
  ⟨.mux, #[64, 65, 66, 67, 68, 69, 70, 71], #[3, 4, 5, 6, 7, 8, 9, 10], #[78], 8, false, false⟩
] := rfl

abbrev ModelState := State (AxisRegister.State 8) 1

def encode (s : ModelState) : Array Bool :=
  skidEncode s.1

def Related (q : Array Bool) (s : ModelState) : Prop := q = encode s

theorem initialRelated : Related Gen.Pipeline1.initial (stage 8 1).init := by unfold Related; decide

theorem observeRelated (q : Array Bool) (s : ModelState) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    (Gen.Pipeline1.tick (axisInputs false v d r side) q).1 =
      axisOutputs ((stage 8 1).bwd s v d r) ((stage 8 1).fwd s v d).1 ((stage 8 1).fwd s v d).2 := by
  subst q
  simp only [tickEval, graphCells]
  simp (config := { maxSteps := 1000000 }) [Gen.Pipeline1, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1, axisInputs,
    axisOutputs, encode, skidEncode, payloadBits, stage, chain, Stage.seq, AxisRegister.stage,
    List.range_eq_range', List.range']

theorem stepRelated (q : Array Bool) (s : ModelState) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Pipeline1.tick (axisInputs false v d r side) q).2 ((stage 8 1).next s v d r) := by
  subst q
  rcases s with ⟨⟨r1, v1, d1, tv1, td1⟩, _⟩
  simp only [Related, tickEval, graphCells]
  simp (config := { maxSteps := 1000000 }) [Gen.Pipeline1, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1, axisInputs,
    encode, skidEncode, payloadBits, stage, chain, Stage.seq, AxisRegister.stage, AxisRegister.nextState,
    iteReady, iteValid, iteData, iteTempValid, iteTempData, iteBit, List.range_eq_range', List.range']
  all_goals grind


def clearControl (s : ModelState) : ModelState := ⟨{ s.1 with ready := false, valid := false, tempValid := false }, ()⟩

theorem resetRelated (q : Array Bool) (s : ModelState) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Pipeline1.tick (axisInputs true v d r side) q).2
      (clearControl ((stage 8 1).next s v d r)) := by
  subst q
  rcases s with ⟨⟨r1, v1, d1, tv1, td1⟩, _⟩
  simp only [Related, tickEval, graphCells]
  simp (config := { maxSteps := 1000000 }) [Gen.Pipeline1, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1, axisInputs,
    encode, clearControl, skidEncode, payloadBits, stage, chain, Stage.seq, AxisRegister.stage, AxisRegister.nextState,
    iteReady, iteValid, iteData, iteTempValid, iteTempData, iteBit, List.range_eq_range', List.range']
  all_goals grind

end StreamLib.Refinement.Pipeline1
