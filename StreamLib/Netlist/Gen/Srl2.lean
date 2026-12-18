import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def Srl2Cells0 : Array Cell := #[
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
]

def Srl2 : Graph :=
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 8⟩, ⟨"s_axis_tkeep", 1⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩, ⟨"count", 2⟩]
    initial := #[false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    cells := Srl2Cells0
    data := #[56, 69, 70, 71, 72, 73, 74, 75, 76, 1, 57, 77, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 33]
    next := #[112, 113, 93, 92, 103, 104, 105, 106, 107, 108, 109, 110, 111, 94, 95, 96, 97, 98, 99, 100, 101, 102] }

end StreamLib.Netlist.Gen
