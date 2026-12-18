import StreamLib.Refinement.ProofTools
import StreamLib.Blocks.AxisPipelineRegister
import StreamLib.Netlist.Gen.Pipeline2

namespace StreamLib.Refinement.Pipeline2
open StreamLib.Netlist
open StreamLib.AxisPipelineRegister
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.Pipeline2.cells = #[
  ⟨.logicNot, #[51], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[12], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[41], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[53], 1, false, false⟩,
  ⟨.mux, #[51], #[0], #[53], 1, false, false⟩,
  ⟨.mux, #[41], #[51], #[53], 1, false, false⟩,
  ⟨.logicNot, #[72], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[41], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[62], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[31], 1, false, false⟩,
  ⟨.mux, #[72], #[0], #[31], 1, false, false⟩,
  ⟨.mux, #[62], #[72], #[31], 1, false, false⟩,
  ⟨.logicOr, #[76], #[75], #[], 1, false, false⟩,
  ⟨.logicOr, #[53], #[76], #[], 1, false, false⟩,
  ⟨.mux, #[77], #[0], #[32], 1, false, false⟩,
  ⟨.logicOr, #[82], #[81], #[], 1, false, false⟩,
  ⟨.logicOr, #[31], #[82], #[], 1, false, false⟩,
  ⟨.mux, #[83], #[0], #[53], 1, false, false⟩,
  ⟨.logicAnd, #[74], #[86], #[], 1, false, false⟩,
  ⟨.mux, #[42], #[52], #[88], 1, false, false⟩,
  ⟨.mux, #[33, 34, 35, 36, 37, 38, 39, 40], #[43, 44, 45, 46, 47, 48, 49, 50], #[88], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[87], 1, false, false⟩,
  ⟨.mux, #[41], #[12], #[87], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[87], 1, false, false⟩,
  ⟨.mux, #[12], #[51], #[87], 1, false, false⟩,
  ⟨.logicAnd, #[80], #[89], #[], 1, false, false⟩,
  ⟨.mux, #[63], #[73], #[91], 1, false, false⟩,
  ⟨.mux, #[54, 55, 56, 57, 58, 59, 60, 61], #[64, 65, 66, 67, 68, 69, 70, 71], #[91], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[90], 1, false, false⟩,
  ⟨.mux, #[62], #[41], #[90], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[90], 1, false, false⟩,
  ⟨.mux, #[41], #[72], #[90], 1, false, false⟩,
  ⟨.logicOr, #[53], #[92], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[104], #[32], 1, false, false⟩,
  ⟨.mux, #[0], #[102], #[32], 1, false, false⟩,
  ⟨.mux, #[78], #[105], #[32], 1, false, false⟩,
  ⟨.mux, #[79], #[103], #[32], 1, false, false⟩,
  ⟨.logicOr, #[31], #[106], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[118], #[53], 1, false, false⟩,
  ⟨.mux, #[0], #[116], #[53], 1, false, false⟩,
  ⟨.mux, #[84], #[119], #[53], 1, false, false⟩,
  ⟨.mux, #[85], #[117], #[53], 1, false, false⟩,
  ⟨.mux, #[123], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[124], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[120], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[52], #[13], #[121], 1, false, false⟩,
  ⟨.mux, #[43, 44, 45, 46, 47, 48, 49, 50], #[3, 4, 5, 6, 7, 8, 9, 10], #[121], 8, false, false⟩,
  ⟨.mux, #[93], #[13], #[122], 1, false, false⟩,
  ⟨.mux, #[94, 95, 96, 97, 98, 99, 100, 101], #[3, 4, 5, 6, 7, 8, 9, 10], #[122], 8, false, false⟩,
  ⟨.mux, #[128], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[129], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[125], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[73], #[42], #[126], 1, false, false⟩,
  ⟨.mux, #[64, 65, 66, 67, 68, 69, 70, 71], #[33, 34, 35, 36, 37, 38, 39, 40], #[126], 8, false, false⟩,
  ⟨.mux, #[107], #[42], #[127], 1, false, false⟩,
  ⟨.mux, #[108, 109, 110, 111, 112, 113, 114, 115], #[33, 34, 35, 36, 37, 38, 39, 40], #[127], 8, false, false⟩
] := rfl

abbrev ModelState := State (AxisRegister.State 8) 2

def encode (s : ModelState) : Array Bool :=
  skidEncode s.1 ++ skidEncode s.2.1

def Related (q : Array Bool) (s : ModelState) : Prop := q = encode s

theorem initialRelated : Related Gen.Pipeline2.initial (stage 8 2).init := by unfold Related; decide

theorem observeRelated (q : Array Bool) (s : ModelState) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    (Gen.Pipeline2.tick (axisInputs false v d r side) q).1 =
      axisOutputs ((stage 8 2).bwd s v d r) ((stage 8 2).fwd s v d).1 ((stage 8 2).fwd s v d).2 := by
  subst q
  simp only [tickEval, graphCells]
  simp (config := { maxSteps := 1000000 }) [Gen.Pipeline2, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1, axisInputs,
    axisOutputs, encode, skidEncode, payloadBits, stage, chain, Stage.seq, AxisRegister.stage,
    List.range_eq_range', List.range']

theorem stepRelated (q : Array Bool) (s : ModelState) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Pipeline2.tick (axisInputs false v d r side) q).2 ((stage 8 2).next s v d r) := by
  subst q
  rcases s with ⟨⟨r1, v1, d1, tv1, td1⟩, ⟨r2, v2, d2, tv2, td2⟩, _⟩
  simp only [Related, tickEval, graphCells]
  simp (config := { maxSteps := 1000000 }) [Gen.Pipeline2, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1, axisInputs,
    encode, skidEncode, payloadBits, stage, chain, Stage.seq, AxisRegister.stage, AxisRegister.nextState,
    iteReady, iteValid, iteData, iteTempValid, iteTempData, iteBit, List.range_eq_range', List.range']
  all_goals grind


def clearControl (s : ModelState) : ModelState := ⟨{ s.1 with ready := false, valid := false, tempValid := false }, { s.2.1 with ready := false, valid := false, tempValid := false }, ()⟩

theorem resetRelated (q : Array Bool) (s : ModelState) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Pipeline2.tick (axisInputs true v d r side) q).2
      (clearControl ((stage 8 2).next s v d r)) := by
  subst q
  rcases s with ⟨⟨r1, v1, d1, tv1, td1⟩, ⟨r2, v2, d2, tv2, td2⟩, _⟩
  simp only [Related, tickEval, graphCells]
  simp (config := { maxSteps := 1000000 }) [Gen.Pipeline2, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1, axisInputs,
    encode, clearControl, skidEncode, payloadBits, stage, chain, Stage.seq, AxisRegister.stage, AxisRegister.nextState,
    iteReady, iteValid, iteData, iteTempValid, iteTempData, iteBit, List.range_eq_range', List.range']
  all_goals grind

end StreamLib.Refinement.Pipeline2
