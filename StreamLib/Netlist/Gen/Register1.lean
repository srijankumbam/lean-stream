import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def Register1Cells0 : Array Cell := #[
  ⟨.mux, #[41], #[0], #[31], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[32], 1, false, false⟩,
  ⟨.mux, #[42], #[13], #[44], 1, false, false⟩,
  ⟨.mux, #[33, 34, 35, 36, 37, 38, 39, 40], #[3, 4, 5, 6, 7, 8, 9, 10], #[44], 8, false, false⟩,
  ⟨.mux, #[43], #[12], #[32], 1, false, false⟩,
  ⟨.logicNot, #[54], #[], #[], 1, false, false⟩,
  ⟨.mux, #[54], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[55], #[0], #[2], 1, false, false⟩
]

def Register1 : Graph :=
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 8⟩, ⟨"s_axis_tkeep", 1⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩]
    initial := #[false, false, false, false, false, false, false, false, false, false, false]
    cells := Register1Cells0
    data := #[32, 33, 34, 35, 36, 37, 38, 39, 40, 1, 41, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    next := #[57, 46, 47, 48, 49, 50, 51, 52, 53, 56, 45] }

end StreamLib.Netlist.Gen
