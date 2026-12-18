import StreamLib.Refinement.ProofTools
import StreamLib.Netlist.Gen.AdapterBypass
open StreamLib.AxisRegister

namespace StreamLib.Refinement.AdapterBypass
open StreamLib.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

private theorem graphCells : Gen.AdapterBypass.cells = #[] := rfl

def encode (_ : Unit) : Array Bool := #[]
def Related (q : Array Bool) (s : Unit) : Prop := q = encode s

theorem initialRelated : Related Gen.AdapterBypass.initial (bypass 8).init := by unfold Related; decide

theorem observeRelated (q : Array Bool) (s : Unit) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    (Gen.AdapterBypass.tick (axisInputs false v d r side) q).1 =
      axisOutputs ((bypass 8).bwd s v d r) ((bypass 8).fwd s v d).1 ((bypass 8).fwd s v d).2 := by
  subst q
  simp only [tickEval, graphCells]
  simp [Gen.AdapterBypass, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    axisInputs, axisOutputs, encode, payloadBits, bypass, List.range_eq_range', List.range']

theorem stepRelated (q : Array Bool) (s : Unit) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.AdapterBypass.tick (axisInputs false v d r side) q).2 ((bypass 8).next s v d r) := by
  subst q
  simp only [Related, tickEval, graphCells]
  simp [Gen.AdapterBypass, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    axisInputs, encode, payloadBits, bypass, List.range_eq_range', List.range']
  all_goals grind

theorem resetRelated (q : Array Bool) (s : Unit) (v : Bool)
    (d : BitVec 9) (r : Bool) (side : BitVec 18) (h : Related q s) :
    Related (Gen.AdapterBypass.tick (axisInputs true v d r side) q).2 (()) := by
  subst q
  simp only [Related, tickEval, graphCells]
  simp [Gen.AdapterBypass, evalCells, mux1, mux8, logicNot1, logicAnd1, logicOr1,
    axisInputs, encode, payloadBits, bypass, List.range_eq_range', List.range']
  all_goals grind

end StreamLib.Refinement.AdapterBypass
