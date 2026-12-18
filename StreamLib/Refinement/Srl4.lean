import StreamLib.Refinement.SrlProofTools
import StreamLib.Refinement.ParallelMuxProofTools
import StreamLib.Blocks.AxisSrlFifo
import StreamLib.Netlist.Gen.Srl4

namespace StreamLib.Refinement.Srl4
open StreamLib.Netlist
open StreamLib.AxisSrlFifo
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.Srl4.cells = #[
  ⟨.sub, #[32, 33, 34], #[1], #[], 3, false, false⟩,
  ⟨.logicNot, #[35], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[36], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[32, 33, 34], #[], #[], 1, false, false⟩,
  ⟨.eq, #[32, 33, 34], #[1], #[], 1, false, false⟩,
  ⟨.eq, #[32, 33, 34], #[1, 1], #[], 1, false, false⟩,
  ⟨.logicAnd, #[31], #[12], #[], 1, false, false⟩,
  ⟨.add, #[32, 33, 34], #[1], #[], 3, false, false⟩,
  ⟨.logicAnd, #[81], #[76], #[], 1, false, false⟩,
  ⟨.logicAnd, #[31], #[77], #[], 1, false, false⟩,
  ⟨.logicAnd, #[12], #[76], #[], 1, false, false⟩,
  ⟨.eq, #[73, 74], #[1, 1], #[], 1, false, false⟩,
  ⟨.eq, #[73, 74], #[0, 1], #[], 1, false, false⟩,
  ⟨.eq, #[73, 74], #[1], #[], 1, false, false⟩,
  ⟨.logicNot, #[73, 74], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[87], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[86], 1, false, false⟩,
  ⟨.pmux, #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[64, 65, 66, 67, 68, 69, 70, 71, 72, 55, 56, 57, 58, 59, 60, 61, 62, 63, 46, 47, 48, 49, 50, 51, 52, 53, 54, 37, 38, 39, 40, 41, 42, 43, 44, 45], #[88, 89, 90, 91], 9, false, false⟩,
  ⟨.mux, #[36], #[0], #[87], 1, false, false⟩,
  ⟨.mux, #[35], #[80], #[87], 1, false, false⟩,
  ⟨.mux, #[103], #[79], #[86], 1, false, false⟩,
  ⟨.mux, #[104], #[0], #[86], 1, false, false⟩,
  ⟨.mux, #[92], #[0], #[86], 1, false, false⟩,
  ⟨.mux, #[93], #[0], #[85], 1, false, false⟩,
  ⟨.mux, #[105], #[0], #[85], 1, false, false⟩,
  ⟨.mux, #[107], #[78], #[85], 1, false, false⟩,
  ⟨.mux, #[107], #[1], #[85], 1, false, false⟩,
  ⟨.mux, #[106], #[35], #[85], 1, false, false⟩,
  ⟨.mux, #[32, 33, 34], #[73, 74, 75], #[108], 3, false, false⟩,
  ⟨.mux, #[113, 114, 115], #[82, 83, 84], #[110], 3, false, false⟩,
  ⟨.mux, #[109], #[1], #[2], 1, false, false⟩,
  ⟨.mux, #[112], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[64, 65, 66, 67, 68, 69, 70, 71, 72], #[55, 56, 57, 58, 59, 60, 61, 62, 63], #[111], 9, false, false⟩,
  ⟨.mux, #[55, 56, 57, 58, 59, 60, 61, 62, 63], #[46, 47, 48, 49, 50, 51, 52, 53, 54], #[111], 9, false, false⟩,
  ⟨.mux, #[46, 47, 48, 49, 50, 51, 52, 53, 54], #[37, 38, 39, 40, 41, 42, 43, 44, 45], #[111], 9, false, false⟩,
  ⟨.mux, #[37, 38, 39, 40, 41, 42, 43, 44, 45], #[3, 4, 5, 6, 7, 8, 9, 10, 13], #[111], 9, false, false⟩,
  ⟨.mux, #[116, 117, 118], #[0, 0, 0], #[2], 3, false, false⟩
] := rfl
def countBits (c : BitVec 3) : List Bool := [c.getLsbD 0, c.getLsbD 1, c.getLsbD 2]

def beatBits (d : BitVec 9) : List Bool := payloadBits d ++ [d.getLsbD 0]

def encode (s : State 8 4) : Array Bool :=
  (countBits s.count ++ [s.full,s.empty] ++ beatBits (s.data[0]?.getD 0) ++
    beatBits (s.data[1]?.getD 0) ++ beatBits (s.data[2]?.getD 0) ++ beatBits (s.data[3]?.getD 0)).toArray

def Related (q : Array Bool) (s : State 8 4) : Prop := q = encode s

theorem initialRelated : Related Gen.Srl4.initial (stage 8 4).init := by unfold Related; decide

private theorem countCases (c : BitVec 3) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by
  simp only [← BitVec.toNat_inj]
  change c.toNat = 0 ∨ c.toNat = 1 ∨ c.toNat = 2 ∨ c.toNat = 3 ∨ c.toNat = 4 ∨ c.toNat = 5 ∨ c.toNat = 6 ∨ c.toNat = 7
  have h : c.toNat < 8 := c.toFin.isLt
  omega

theorem observeRelated (q : Array Bool) (s : State 8 4) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    (Gen.Srl4.tick (axisInputs false v d r side) q).1 =
      axisOutputs ((stage 8 4).bwd s v d r) ((stage 8 4).fwd s v d).1 ((stage 8 4).fwd s v d).2 ++
        (countBits s.count).toArray := by
  subst q
  rcases s with ⟨count, full, empty, mem⟩
  rcases countCases count with h | h | h | h | h | h | h | h <;> subst count <;>
    simp only [tickEval, graphCells] <;>
    simp (config := {maxSteps := 1000000}) [Gen.Srl4, evalCells, axisInputs, axisOutputs, encode, countBits, beatBits, payloadBits, stage,
      List.range_eq_range', List.range', mux1, mux2, mux9, logicNot1, logicAnd1, logicOr1, invert1, pmux4, mux3, add3, sub3, eq3x1, eq3x2, eq2, eq2x2, logicNot2, logicNot3]

theorem listGetIte (b : Bool) (a c : List (BitVec 9)) (i : Nat) :
    ((if b then a else c)[i]?.getD 0) = if b then a[i]?.getD 0 else c[i]?.getD 0 := by cases b <;> rfl

theorem listGetCond (b : Bool) (a c : List (BitVec 9)) (i : Nat) :
    ((bif b then a else c)[i]?.getD 0) = (bif b then a[i]?.getD 0 else c[i]?.getD 0) := by cases b <;> rfl

theorem shiftGet (d : BitVec 9) (mem : List (BitVec 9)) :
    (d :: mem.take 3)[1]?.getD 0 = mem[0]?.getD 0 := by cases mem <;> rfl

theorem shiftGet2 (d : BitVec 9) (mem : List (BitVec 9)) :
    (d :: mem.take 3)[2]?.getD 0 = mem[1]?.getD 0 := by
  cases mem with
  | nil => rfl
  | cons a mem => cases mem <;> rfl

theorem shiftGet3 (d : BitVec 9) (mem : List (BitVec 9)) :
    (d :: mem.take 3)[3]?.getD 0 = mem[2]?.getD 0 := by
  cases mem with
  | nil => rfl
  | cons a mem => cases mem with
    | nil => rfl
    | cons b mem => cases mem <;> rfl

theorem stepRelated (q : Array Bool) (s : State 8 4) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Srl4.tick (axisInputs false v d r side) q).2 ((stage 8 4).next s v d r) := by
  subst q
  rcases s with ⟨count, full, empty, mem⟩
  simp only [Related, tickEval, graphCells]
  simp (config := {maxSteps := 1000000}) [Gen.Srl4, evalCells, axisInputs, encode, countBits, beatBits,
    payloadBits, stage, nextState, List.range_eq_range', List.range',
    mux1, mux2, mux9, logicNot1, logicAnd1, logicOr1, invert1, pmux4, mux3, add3, sub3, eq3x1, eq3x2, eq2, eq2x2, logicNot2, logicNot3, listGetIte, listGetCond, shiftGet, shiftGet2, shiftGet3, iteBit]
  all_goals rcases countCases count with h | h | h | h | h | h | h | h <;> subst count <;>
    cases full <;> cases empty <;> cases v <;> cases r <;> simp_all

theorem resetRelated (q : Array Bool) (s : State 8 4) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.Srl4.tick (axisInputs true v d r side) q).2
      (afterReset 8 4 (nextState s v d r).data).init := by
  subst q
  rcases s with ⟨count, full, empty, mem⟩
  simp only [Related, tickEval, graphCells]
  simp (config := {maxSteps := 1000000}) [Gen.Srl4, evalCells, axisInputs, encode, countBits, beatBits,
    payloadBits, stage, afterReset, nextState, List.range_eq_range', List.range',
    mux1, mux2, mux9, logicNot1, logicAnd1, logicOr1, invert1, pmux4, mux3, add3, sub3, eq3x1, eq3x2, eq2, eq2x2, logicNot2, logicNot3, listGetIte, listGetCond, shiftGet, shiftGet2, shiftGet3, iteBit]
  all_goals rcases countCases count with h | h | h | h | h | h | h | h <;> subst count <;>
    cases full <;> cases empty <;> cases v <;> cases r <;> simp_all

end StreamLib.Refinement.Srl4