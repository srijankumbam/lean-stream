import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def SkidRegCells0 : Array Cell := #[
  ⟨.logicNot, #[12], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[30], #[], #[], 1, false, false⟩,
  ⟨.logicOr, #[3], #[30], #[], 1, false, false⟩,
  ⟨.logicNot, #[21], #[], #[], 1, false, false⟩,
  ⟨.mux, #[4, 5, 6, 7, 8, 9, 10, 11], #[22, 23, 24, 25, 26, 27, 28, 29], #[30], 8, false, false⟩,
  ⟨.mux, #[30], #[0], #[12], 1, false, false⟩,
  ⟨.logicAnd, #[3], #[32], #[], 1, false, false⟩,
  ⟨.logicAnd, #[21], #[31], #[], 1, false, false⟩,
  ⟨.logicOr, #[34], #[12], #[], 1, false, false⟩,
  ⟨.logicAnd, #[44], #[45], #[], 1, false, false⟩,
  ⟨.mux, #[13, 14, 15, 16, 17, 18, 19, 20], #[35, 36, 37, 38, 39, 40, 41, 42], #[46], 8, false, false⟩,
  ⟨.mux, #[21], #[33], #[46], 1, false, false⟩,
  ⟨.mux, #[56], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[43], #[1], #[47], 1, false, false⟩,
  ⟨.mux, #[58], #[0], #[2], 1, false, false⟩
]

def SkidReg : Graph :=
  { inputs := [⟨"i_reset", 1⟩, ⟨"i_valid", 1⟩, ⟨"i_data", 8⟩, ⟨"i_ready", 1⟩]
    outputs := [⟨"o_ready", 1⟩, ⟨"o_valid", 1⟩, ⟨"o_data", 8⟩]
    initial := #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    cells := SkidRegCells0
    data := #[32, 21, 13, 14, 15, 16, 17, 18, 19, 20]
    next := #[48, 49, 50, 51, 52, 53, 54, 55, 57, 35, 36, 37, 38, 39, 40, 41, 42, 59] }

end StreamLib.Netlist.Gen
