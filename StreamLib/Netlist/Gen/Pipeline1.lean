import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def Pipeline1Cells0 : Array Cell := #[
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
  ⟨.mux, #[42], #[52], #[61], 1, false, false⟩,
  ⟨.mux, #[33, 34, 35, 36, 37, 38, 39, 40], #[43, 44, 45, 46, 47, 48, 49, 50], #[61], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[60], 1, false, false⟩,
  ⟨.mux, #[41], #[12], #[60], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[60], 1, false, false⟩,
  ⟨.mux, #[12], #[51], #[60], 1, false, false⟩,
  ⟨.logicOr, #[31], #[62], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[74], #[32], 1, false, false⟩,
  ⟨.mux, #[0], #[72], #[32], 1, false, false⟩,
  ⟨.mux, #[57], #[75], #[32], 1, false, false⟩,
  ⟨.mux, #[58], #[73], #[32], 1, false, false⟩,
  ⟨.mux, #[79], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[80], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[76], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[52], #[13], #[77], 1, false, false⟩,
  ⟨.mux, #[43, 44, 45, 46, 47, 48, 49, 50], #[3, 4, 5, 6, 7, 8, 9, 10], #[77], 8, false, false⟩,
  ⟨.mux, #[63], #[13], #[78], 1, false, false⟩,
  ⟨.mux, #[64, 65, 66, 67, 68, 69, 70, 71], #[3, 4, 5, 6, 7, 8, 9, 10], #[78], 8, false, false⟩
]

def Pipeline1 : Graph :=
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 8⟩, ⟨"s_axis_tkeep", 1⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩]
    initial := #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    cells := Pipeline1Cells0
    data := #[32, 33, 34, 35, 36, 37, 38, 39, 40, 1, 41, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    next := #[83, 94, 95, 96, 97, 98, 99, 100, 101, 82, 93, 85, 86, 87, 88, 89, 90, 91, 92, 81, 84] }

end StreamLib.Netlist.Gen
