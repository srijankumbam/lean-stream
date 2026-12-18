import StreamLib.Refinement.ProofTools
import StreamLib.Blocks.AxisPipelineRegister
import StreamLib.Netlist.Gen.Pipeline4

namespace StreamLib.Refinement.Pipeline4
open StreamLib.Netlist
open StreamLib.AxisPipelineRegister
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.Pipeline4.cells = #[
  ⟨.logicNot, #[51], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[12], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[41], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[53], 1, false, false⟩,
  ⟨.mux, #[51], #[0], #[53], 1, false, false⟩,
  ⟨.mux, #[41], #[51], #[53], 1, false, false⟩,
  ⟨.logicNot, #[72], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[41], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[62], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[74], 1, false, false⟩,
  ⟨.mux, #[72], #[0], #[74], 1, false, false⟩,
  ⟨.mux, #[62], #[72], #[74], 1, false, false⟩,
  ⟨.logicNot, #[93], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[62], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[83], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[95], 1, false, false⟩,
  ⟨.mux, #[93], #[0], #[95], 1, false, false⟩,
  ⟨.mux, #[83], #[93], #[95], 1, false, false⟩,
  ⟨.logicNot, #[114], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[83], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[104], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[31], 1, false, false⟩,
  ⟨.mux, #[114], #[0], #[31], 1, false, false⟩,
  ⟨.mux, #[104], #[114], #[31], 1, false, false⟩,
  ⟨.logicOr, #[118], #[117], #[], 1, false, false⟩,
  ⟨.logicOr, #[53], #[118], #[], 1, false, false⟩,
  ⟨.mux, #[119], #[0], #[32], 1, false, false⟩,
  ⟨.logicOr, #[124], #[123], #[], 1, false, false⟩,
  ⟨.logicOr, #[74], #[124], #[], 1, false, false⟩,
  ⟨.mux, #[125], #[0], #[53], 1, false, false⟩,
  ⟨.logicOr, #[130], #[129], #[], 1, false, false⟩,
  ⟨.logicOr, #[95], #[130], #[], 1, false, false⟩,
  ⟨.mux, #[131], #[0], #[74], 1, false, false⟩,
  ⟨.logicOr, #[136], #[135], #[], 1, false, false⟩,
  ⟨.logicOr, #[31], #[136], #[], 1, false, false⟩,
  ⟨.mux, #[137], #[0], #[95], 1, false, false⟩,
  ⟨.logicAnd, #[116], #[140], #[], 1, false, false⟩,
  ⟨.mux, #[42], #[52], #[142], 1, false, false⟩,
  ⟨.mux, #[33, 34, 35, 36, 37, 38, 39, 40], #[43, 44, 45, 46, 47, 48, 49, 50], #[142], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[141], 1, false, false⟩,
  ⟨.mux, #[41], #[12], #[141], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[141], 1, false, false⟩,
  ⟨.mux, #[12], #[51], #[141], 1, false, false⟩,
  ⟨.logicAnd, #[122], #[143], #[], 1, false, false⟩,
  ⟨.mux, #[63], #[73], #[145], 1, false, false⟩,
  ⟨.mux, #[54, 55, 56, 57, 58, 59, 60, 61], #[64, 65, 66, 67, 68, 69, 70, 71], #[145], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[144], 1, false, false⟩,
  ⟨.mux, #[62], #[41], #[144], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[144], 1, false, false⟩,
  ⟨.mux, #[41], #[72], #[144], 1, false, false⟩,
  ⟨.logicAnd, #[128], #[146], #[], 1, false, false⟩,
  ⟨.mux, #[84], #[94], #[148], 1, false, false⟩,
  ⟨.mux, #[75, 76, 77, 78, 79, 80, 81, 82], #[85, 86, 87, 88, 89, 90, 91, 92], #[148], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[147], 1, false, false⟩,
  ⟨.mux, #[83], #[62], #[147], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[147], 1, false, false⟩,
  ⟨.mux, #[62], #[93], #[147], 1, false, false⟩,
  ⟨.logicAnd, #[134], #[149], #[], 1, false, false⟩,
  ⟨.mux, #[105], #[115], #[151], 1, false, false⟩,
  ⟨.mux, #[96, 97, 98, 99, 100, 101, 102, 103], #[106, 107, 108, 109, 110, 111, 112, 113], #[151], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[150], 1, false, false⟩,
  ⟨.mux, #[104], #[83], #[150], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[150], 1, false, false⟩,
  ⟨.mux, #[83], #[114], #[150], 1, false, false⟩
] ++ #[
  ⟨.logicOr, #[53], #[152], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[164], #[32], 1, false, false⟩,
  ⟨.mux, #[0], #[162], #[32], 1, false, false⟩,
  ⟨.mux, #[120], #[165], #[32], 1, false, false⟩,
  ⟨.mux, #[121], #[163], #[32], 1, false, false⟩,
  ⟨.logicOr, #[74], #[166], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[178], #[53], 1, false, false⟩,
  ⟨.mux, #[0], #[176], #[53], 1, false, false⟩,
  ⟨.mux, #[126], #[179], #[53], 1, false, false⟩,
  ⟨.mux, #[127], #[177], #[53], 1, false, false⟩,
  ⟨.logicOr, #[95], #[180], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[192], #[74], 1, false, false⟩,
  ⟨.mux, #[0], #[190], #[74], 1, false, false⟩,
  ⟨.mux, #[132], #[193], #[74], 1, false, false⟩,
  ⟨.mux, #[133], #[191], #[74], 1, false, false⟩,
  ⟨.logicOr, #[31], #[194], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[206], #[95], 1, false, false⟩,
  ⟨.mux, #[0], #[204], #[95], 1, false, false⟩,
  ⟨.mux, #[138], #[207], #[95], 1, false, false⟩,
  ⟨.mux, #[139], #[205], #[95], 1, false, false⟩,
  ⟨.mux, #[211], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[212], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[208], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[52], #[13], #[209], 1, false, false⟩,
  ⟨.mux, #[43, 44, 45, 46, 47, 48, 49, 50], #[3, 4, 5, 6, 7, 8, 9, 10], #[209], 8, false, false⟩,
  ⟨.mux, #[153], #[13], #[210], 1, false, false⟩,
  ⟨.mux, #[154, 155, 156, 157, 158, 159, 160, 161], #[3, 4, 5, 6, 7, 8, 9, 10], #[210], 8, false, false⟩,
  ⟨.mux, #[216], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[217], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[213], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[73], #[42], #[214], 1, false, false⟩,
  ⟨.mux, #[64, 65, 66, 67, 68, 69, 70, 71], #[33, 34, 35, 36, 37, 38, 39, 40], #[214], 8, false, false⟩,
  ⟨.mux, #[167], #[42], #[215], 1, false, false⟩,
  ⟨.mux, #[168, 169, 170, 171, 172, 173, 174, 175], #[33, 34, 35, 36, 37, 38, 39, 40], #[215], 8, false, false⟩,
  ⟨.mux, #[221], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[222], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[218], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[94], #[63], #[219], 1, false, false⟩,
  ⟨.mux, #[85, 86, 87, 88, 89, 90, 91, 92], #[54, 55, 56, 57, 58, 59, 60, 61], #[219], 8, false, false⟩,
  ⟨.mux, #[181], #[63], #[220], 1, false, false⟩,
  ⟨.mux, #[182, 183, 184, 185, 186, 187, 188, 189], #[54, 55, 56, 57, 58, 59, 60, 61], #[220], 8, false, false⟩,
  ⟨.mux, #[226], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[227], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[223], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[115], #[84], #[224], 1, false, false⟩,
  ⟨.mux, #[106, 107, 108, 109, 110, 111, 112, 113], #[75, 76, 77, 78, 79, 80, 81, 82], #[224], 8, false, false⟩,
  ⟨.mux, #[195], #[84], #[225], 1, false, false⟩,
  ⟨.mux, #[196, 197, 198, 199, 200, 201, 202, 203], #[75, 76, 77, 78, 79, 80, 81, 82], #[225], 8, false, false⟩
] := rfl

abbrev ModelState := State (AxisRegister.State 8) 4

def encode (s : ModelState) : Array Bool :=
  skidEncode s.1 ++ skidEncode s.2.1 ++ skidEncode s.2.2.1 ++ skidEncode s.2.2.2.1

def Related (q : Array Bool) (s : ModelState) : Prop := q = encode s

theorem initialRelated : Related Gen.Pipeline4.initial (stage 8 4).init := by unfold Related; decide

theorem observeRelated (q : Array Bool) (s : ModelState) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    (Gen.Pipeline4.tick (axisInputs false v d r side) q).1 =
      axisOutputs ((stage 8 4).bwd s v d r) ((stage 8 4).fwd s v d).1 ((stage 8 4).fwd s v d).2 := by
  subst q
  simp only [tickEval, graphCells]
  simp (config := { maxSteps := 1000000 }) [Gen.Pipeline4, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1, axisInputs,
    axisOutputs, encode, skidEncode, payloadBits, stage, chain, Stage.seq, AxisRegister.stage,
    List.range_eq_range', List.range']

theorem stepRelated (q : Array Bool) (s : ModelState) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Pipeline4.tick (axisInputs false v d r side) q).2 ((stage 8 4).next s v d r) := by
  subst q
  rcases s with ⟨⟨r1, v1, d1, tv1, td1⟩, ⟨r2, v2, d2, tv2, td2⟩, ⟨r3, v3, d3, tv3, td3⟩, ⟨r4, v4, d4, tv4, td4⟩, _⟩
  simp only [Related, tickEval, graphCells]
  simp (config := { maxSteps := 1000000 }) [Gen.Pipeline4, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1, axisInputs,
    encode, skidEncode, payloadBits, stage, chain, Stage.seq, AxisRegister.stage, AxisRegister.nextState,
    iteReady, iteValid, iteData, iteTempValid, iteTempData, iteBit, List.range_eq_range', List.range']
  all_goals grind


def clearControl (s : ModelState) : ModelState := ⟨{ s.1 with ready := false, valid := false, tempValid := false }, { s.2.1 with ready := false, valid := false, tempValid := false }, { s.2.2.1 with ready := false, valid := false, tempValid := false }, { s.2.2.2.1 with ready := false, valid := false, tempValid := false }, ()⟩

theorem resetRelated (q : Array Bool) (s : ModelState) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Pipeline4.tick (axisInputs true v d r side) q).2
      (clearControl ((stage 8 4).next s v d r)) := by
  subst q
  rcases s with ⟨⟨r1, v1, d1, tv1, td1⟩, ⟨r2, v2, d2, tv2, td2⟩, ⟨r3, v3, d3, tv3, td3⟩, ⟨r4, v4, d4, tv4, td4⟩, _⟩
  simp only [Related, tickEval, graphCells]
  simp (config := { maxSteps := 1000000 }) [Gen.Pipeline4, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1, axisInputs,
    encode, clearControl, skidEncode, payloadBits, stage, chain, Stage.seq, AxisRegister.stage, AxisRegister.nextState,
    iteReady, iteValid, iteData, iteTempValid, iteTempData, iteBit, List.range_eq_range', List.range']
  all_goals grind

end StreamLib.Refinement.Pipeline4
