import StreamLib.Refinement.ProofTools
import StreamLib.Blocks.AxisSrlFifo
import StreamLib.Netlist.Gen.Srl2

namespace StreamLib.Refinement.Srl2
open StreamLib.Netlist
open StreamLib.AxisSrlFifo
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.Srl2.cells = #[
  ⟨.sub, #[32, 33], #[1], #[], 2, false, false⟩,
  ⟨.logicNot, #[34], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[35], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[32, 33], #[], #[], 1, false, false⟩,
  ⟨.eq, #[32, 33], #[1], #[], 1, false, false⟩,
  ⟨.logicAnd, #[31], #[12], #[], 1, false, false⟩,
  ⟨.add, #[32, 33], #[1], #[], 2, false, false⟩,
  ⟨.logicAnd, #[60], #[56], #[], 1, false, false⟩,
  ⟨.logicAnd, #[31], #[57], #[], 1, false, false⟩,
  ⟨.logicAnd, #[12], #[56], #[], 1, false, false⟩,
  ⟨.inv, #[54], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[65], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[64], 1, false, false⟩,
  ⟨.pmux, #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[45, 46, 47, 48, 49, 50, 51, 52, 53, 36, 37, 38, 39, 40, 41, 42, 43, 44], #[54, 66], 9, false, false⟩,
  ⟨.mux, #[35], #[0], #[65], 1, false, false⟩,
  ⟨.mux, #[34], #[59], #[65], 1, false, false⟩,
  ⟨.mux, #[78], #[59], #[64], 1, false, false⟩,
  ⟨.mux, #[79], #[0], #[64], 1, false, false⟩,
  ⟨.mux, #[67], #[0], #[64], 1, false, false⟩,
  ⟨.mux, #[68], #[0], #[63], 1, false, false⟩,
  ⟨.mux, #[80], #[0], #[63], 1, false, false⟩,
  ⟨.mux, #[82], #[58], #[63], 1, false, false⟩,
  ⟨.mux, #[82], #[1], #[63], 1, false, false⟩,
  ⟨.mux, #[81], #[34], #[63], 1, false, false⟩,
  ⟨.mux, #[32, 33], #[54, 55], #[83], 2, false, false⟩,
  ⟨.mux, #[88, 89], #[61, 62], #[85], 2, false, false⟩,
  ⟨.mux, #[84], #[1], #[2], 1, false, false⟩,
  ⟨.mux, #[87], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[45, 46, 47, 48, 49, 50, 51, 52, 53], #[36, 37, 38, 39, 40, 41, 42, 43, 44], #[86], 9, false, false⟩,
  ⟨.mux, #[36, 37, 38, 39, 40, 41, 42, 43, 44], #[3, 4, 5, 6, 7, 8, 9, 10, 13], #[86], 9, false, false⟩,
  ⟨.mux, #[90, 91], #[0, 0], #[2], 2, false, false⟩
] := rfl
def countBits (c : BitVec 2) : List Bool := [c.getLsbD 0, c.getLsbD 1]

def beatBits (d : BitVec 9) : List Bool := payloadBits d ++ [d.getLsbD 0]

def encode (s : State 8 2) : Array Bool :=
  (countBits s.count ++ [s.full,s.empty] ++ beatBits (s.data[0]?.getD 0) ++
    beatBits (s.data[1]?.getD 0)).toArray

def Related (q : Array Bool) (s : State 8 2) : Prop := q = encode s

theorem initialRelated : Related Gen.Srl2.initial (stage 8 2).init := by unfold Related; decide

private theorem countCases (c : BitVec 2) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  simp only [← BitVec.toNat_inj]
  change c.toNat = 0 ∨ c.toNat = 1 ∨ c.toNat = 2 ∨ c.toNat = 3
  have h : c.toNat < 4 := c.toFin.isLt
  omega

theorem observeRelated (q : Array Bool) (s : State 8 2) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    (Gen.Srl2.tick (axisInputs false v d r side) q).1 =
      axisOutputs ((stage 8 2).bwd s v d r) ((stage 8 2).fwd s v d).1 ((stage 8 2).fwd s v d).2 ++
        (countBits s.count).toArray := by
  subst q
  rcases s with ⟨count, full, empty, mem⟩
  rcases countCases count with h | h | h | h <;> subst count <;>
    simp only [tickEval, graphCells] <;>
    simp (config := {maxSteps := 1000000}) [Gen.Srl2, evalCells, axisInputs, axisOutputs, encode, countBits, beatBits, payloadBits, stage,
      List.range_eq_range', List.range', mux1, mux2, mux9, logicNot1, logicAnd1, logicOr1, invert1, pmux2, add2, sub2, eq2, logicNot2]

theorem listGetIte (b : Bool) (a c : List (BitVec 9)) (i : Nat) :
    ((if b then a else c)[i]?.getD 0) = if b then a[i]?.getD 0 else c[i]?.getD 0 := by cases b <;> rfl

theorem listGetCond (b : Bool) (a c : List (BitVec 9)) (i : Nat) :
    ((bif b then a else c)[i]?.getD 0) = (bif b then a[i]?.getD 0 else c[i]?.getD 0) := by cases b <;> rfl

theorem shiftGet (d : BitVec 9) (mem : List (BitVec 9)) :
    (d :: mem.take 1)[1]?.getD 0 = mem[0]?.getD 0 := by cases mem <;> rfl

theorem stepRelated (q : Array Bool) (s : State 8 2) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Srl2.tick (axisInputs false v d r side) q).2 ((stage 8 2).next s v d r) := by
  subst q
  rcases s with ⟨count, full, empty, mem⟩
  simp only [Related, tickEval, graphCells]
  simp (config := {maxSteps := 1000000}) [Gen.Srl2, evalCells, axisInputs, encode, countBits, beatBits,
    payloadBits, stage, nextState, List.range_eq_range', List.range',
    mux1, mux2, mux9, logicNot1, logicAnd1, logicOr1, invert1, pmux2, add2, sub2, eq2, logicNot2, listGetIte, listGetCond, shiftGet, iteBit]
  all_goals rcases countCases count with h | h | h | h <;> subst count <;>
    cases full <;> cases empty <;> cases v <;> cases r <;> simp_all

theorem resetRelated (q : Array Bool) (s : State 8 2) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Srl2.tick (axisInputs true v d r side) q).2
      (afterReset 8 2 (nextState s v d r).data).init := by
  subst q
  rcases s with ⟨count, full, empty, mem⟩
  simp only [Related, tickEval, graphCells]
  simp (config := {maxSteps := 1000000}) [Gen.Srl2, evalCells, axisInputs, encode, countBits, beatBits,
    payloadBits, stage, afterReset, nextState, List.range_eq_range', List.range',
    mux1, mux2, mux9, logicNot1, logicAnd1, logicOr1, invert1, pmux2, add2, sub2, eq2, logicNot2, listGetIte, listGetCond, shiftGet, iteBit]
  all_goals rcases countCases count with h | h | h | h <;> subst count <;>
    cases full <;> cases empty <;> cases v <;> cases r <;> simp_all

end StreamLib.Refinement.Srl2