import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def SkidLowpowerCells0 : Array Cell := #[
  ⟨.logicNot, #[12], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[30], #[], #[], 1, false, false⟩,
  ⟨.logicOr, #[3], #[30], #[], 1, false, false⟩,
  ⟨.logicNot, #[21], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0, 0, 0, 0, 0, 0, 0, 0], #[4, 5, 6, 7, 8, 9, 10, 11], #[3], 8, false, false⟩,
  ⟨.mux, #[30], #[0], #[12], 1, false, false⟩,
  ⟨.logicAnd, #[21], #[31], #[], 1, false, false⟩,
  ⟨.logicAnd, #[3], #[32], #[], 1, false, false⟩,
  ⟨.logicOr, #[34], #[12], #[], 1, false, false⟩,
  ⟨.mux, #[35, 36, 37, 38, 39, 40, 41, 42], #[22, 23, 24, 25, 26, 27, 28, 29], #[30], 8, false, false⟩,
  ⟨.logicAnd, #[45], #[44], #[], 1, false, false⟩,
  ⟨.mux, #[13, 14, 15, 16, 17, 18, 19, 20], #[47, 48, 49, 50, 51, 52, 53, 54], #[46], 8, false, false⟩,
  ⟨.mux, #[21], #[33], #[46], 1, false, false⟩,
  ⟨.mux, #[22, 23, 24, 25, 26, 27, 28, 29], #[4, 5, 6, 7, 8, 9, 10, 11], #[45], 8, false, false⟩,
  ⟨.mux, #[56, 57, 58, 59, 60, 61, 62, 63], #[0, 0, 0, 0, 0, 0, 0, 0], #[2], 8, false, false⟩,
  ⟨.mux, #[64], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[65, 66, 67, 68, 69, 70, 71, 72], #[0, 0, 0, 0, 0, 0, 0, 0], #[46], 8, false, false⟩,
  ⟨.mux, #[43], #[1], #[55], 1, false, false⟩,
  ⟨.mux, #[82, 83, 84, 85, 86, 87, 88, 89], #[0, 0, 0, 0, 0, 0, 0, 0], #[2], 8, false, false⟩,
  ⟨.mux, #[90], #[0], #[2], 1, false, false⟩
]

def SkidLowpower : Graph :=
  { inputs := [⟨"i_reset", 1⟩, ⟨"i_valid", 1⟩, ⟨"i_data", 8⟩, ⟨"i_ready", 1⟩]
    outputs := [⟨"o_ready", 1⟩, ⟨"o_valid", 1⟩, ⟨"o_data", 8⟩]
    initial := #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    cells := SkidLowpowerCells0
    data := #[32, 21, 13, 14, 15, 16, 17, 18, 19, 20]
    next := #[73, 74, 75, 76, 77, 78, 79, 80, 81, 91, 92, 93, 94, 95, 96, 97, 98, 99] }

end StreamLib.Netlist.Gen
