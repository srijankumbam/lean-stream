import StreamLib.Refinement.ProofTools
import StreamLib.Netlist.Gen.Register1
open StreamLib.AxisRegister

namespace StreamLib.Refinement.Register1
open StreamLib.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.Register1.cells = #[
  ⟨.mux, #[41], #[0], #[31], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[32], 1, false, false⟩,
  ⟨.mux, #[42], #[13], #[44], 1, false, false⟩,
  ⟨.mux, #[33, 34, 35, 36, 37, 38, 39, 40], #[3, 4, 5, 6, 7, 8, 9, 10], #[44], 8, false, false⟩,
  ⟨.mux, #[43], #[12], #[32], 1, false, false⟩,
  ⟨.logicNot, #[54], #[], #[], 1, false, false⟩,
  ⟨.mux, #[54], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[55], #[0], #[2], 1, false, false⟩
] := rfl


def Related (q : Array Bool) (s : SimpleState 8) : Prop := q = simpleEncode s

theorem initialRelated : Related Gen.Register1.initial (simple 8).init := by unfold Related; decide

theorem observeRelated (q : Array Bool) (s : SimpleState 8) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    (Gen.Register1.tick (axisInputs false v d r side) q).1 =
      axisOutputs ((simple 8).bwd s v d r) ((simple 8).fwd s v d).1 ((simple 8).fwd s v d).2 := by
  subst q
  simp only [tickEval, graphCells]
  simp [Gen.Register1, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    axisInputs, axisOutputs, simpleEncode, payloadBits, simple, simpleNext, List.range_eq_range', List.range']

theorem stepRelated (q : Array Bool) (s : SimpleState 8) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Register1.tick (axisInputs false v d r side) q).2 ((simple 8).next s v d r) := by
  subst q
  simp only [Related, tickEval, graphCells]
  simp [Gen.Register1, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    axisInputs, simpleEncode, payloadBits, simple, simpleNext, List.range_eq_range', List.range']
  all_goals grind

theorem resetRelated (q : Array Bool) (s : SimpleState 8) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Register1.tick (axisInputs true v d r side) q).2 ({ simpleNext s v d r with ready := false, valid := false }) := by
  subst q
  simp only [Related, tickEval, graphCells]
  simp [Gen.Register1, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    axisInputs, simpleEncode, payloadBits, simple, simpleNext, List.range_eq_range', List.range']
  all_goals grind

end StreamLib.Refinement.Register1
