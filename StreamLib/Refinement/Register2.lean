import StreamLib.Refinement.ProofTools
import StreamLib.Netlist.Gen.Register2
open StreamLib.AxisRegister

namespace StreamLib.Refinement.Register2
open StreamLib.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.Register2.cells = #[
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
  ⟨.mux, #[0], #[1], #[60], 1, false, false⟩,
  ⟨.mux, #[41], #[12], #[60], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[60], 1, false, false⟩,
  ⟨.mux, #[12], #[51], #[60], 1, false, false⟩,
  ⟨.mux, #[42], #[52], #[61], 1, false, false⟩,
  ⟨.mux, #[33, 34, 35, 36, 37, 38, 39, 40], #[43, 44, 45, 46, 47, 48, 49, 50], #[61], 8, false, false⟩,
  ⟨.logicOr, #[31], #[62], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[65], #[32], 1, false, false⟩,
  ⟨.mux, #[0], #[63], #[32], 1, false, false⟩,
  ⟨.mux, #[57], #[66], #[32], 1, false, false⟩,
  ⟨.mux, #[58], #[64], #[32], 1, false, false⟩,
  ⟨.mux, #[79], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[80], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[76], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[52], #[13], #[77], 1, false, false⟩,
  ⟨.mux, #[43, 44, 45, 46, 47, 48, 49, 50], #[3, 4, 5, 6, 7, 8, 9, 10], #[77], 8, false, false⟩,
  ⟨.mux, #[67], #[13], #[78], 1, false, false⟩,
  ⟨.mux, #[68, 69, 70, 71, 72, 73, 74, 75], #[3, 4, 5, 6, 7, 8, 9, 10], #[78], 8, false, false⟩
] := rfl


def Related (q : Array Bool) (s : State 8) : Prop := q = skidEncode s

theorem initialRelated : Related Gen.Register2.initial (stage 8).init := by unfold Related; decide

theorem observeRelated (q : Array Bool) (s : State 8) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    (Gen.Register2.tick (axisInputs false v d r side) q).1 =
      axisOutputs ((stage 8).bwd s v d r) ((stage 8).fwd s v d).1 ((stage 8).fwd s v d).2 := by
  subst q
  rcases s with ⟨ready, valid, data, tempValid, tempData⟩
  simp only [tickEval, graphCells]
  simp [Gen.Register2, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    axisInputs, axisOutputs, skidEncode, payloadBits, stage, nextState, List.range_eq_range', List.range']

theorem stepRelated (q : Array Bool) (s : State 8) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Register2.tick (axisInputs false v d r side) q).2 ((stage 8).next s v d r) := by
  subst q
  rcases s with ⟨ready, valid, data, tempValid, tempData⟩
  simp only [Related, tickEval, graphCells]
  simp [Gen.Register2, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    axisInputs, skidEncode, payloadBits, stage, nextState, List.range_eq_range', List.range']
  all_goals cases ready <;> cases valid <;> cases tempValid <;> cases v <;> cases r <;> simp_all

theorem resetRelated (q : Array Bool) (s : State 8) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Register2.tick (axisInputs true v d r side) q).2 ({ nextState s v d r with ready := false, valid := false, tempValid := false }) := by
  subst q
  rcases s with ⟨ready, valid, data, tempValid, tempData⟩
  simp only [Related, tickEval, graphCells]
  simp [Gen.Register2, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    axisInputs, skidEncode, payloadBits, stage, nextState, List.range_eq_range', List.range']
  all_goals cases ready <;> cases valid <;> cases tempValid <;> cases v <;> cases r <;> simp_all

end StreamLib.Refinement.Register2
