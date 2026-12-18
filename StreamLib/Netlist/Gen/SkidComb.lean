import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def SkidCombCells0 : Array Cell := #[
  ⟨.logicNot, #[12], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[21], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[2], #[], #[], 1, false, false⟩,
  ⟨.logicOr, #[3], #[21], #[], 1, false, false⟩,
  ⟨.mux, #[4, 5, 6, 7, 8, 9, 10, 11], #[13, 14, 15, 16, 17, 18, 19, 20], #[21], 8, false, false⟩,
  ⟨.mux, #[21], #[0], #[12], 1, false, false⟩,
  ⟨.logicAnd, #[3], #[23], #[], 1, false, false⟩,
  ⟨.logicAnd, #[24], #[25], #[], 1, false, false⟩,
  ⟨.logicAnd, #[36], #[22], #[], 1, false, false⟩,
  ⟨.logicAnd, #[35], #[37], #[], 1, false, false⟩,
  ⟨.mux, #[34], #[1], #[38], 1, false, false⟩,
  ⟨.mux, #[39], #[0], #[2], 1, false, false⟩
]

def SkidComb : Graph :=
  { inputs := [⟨"i_reset", 1⟩, ⟨"i_valid", 1⟩, ⟨"i_data", 8⟩, ⟨"i_ready", 1⟩]
    outputs := [⟨"o_ready", 1⟩, ⟨"o_valid", 1⟩, ⟨"o_data", 8⟩]
    initial := #[false, false, false, false, false, false, false, false, false]
    cells := SkidCombCells0
    data := #[23, 36, 26, 27, 28, 29, 30, 31, 32, 33]
    next := #[26, 27, 28, 29, 30, 31, 32, 33, 40] }

end StreamLib.Netlist.Gen
