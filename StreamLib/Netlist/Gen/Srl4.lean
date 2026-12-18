import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def Srl4Cells0 : Array Cell := #[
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
]

def Srl4 : Graph :=
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 8⟩, ⟨"s_axis_tkeep", 1⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩, ⟨"count", 3⟩]
    initial := #[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    cells := Srl4Cells0
    data := #[76, 94, 95, 96, 97, 98, 99, 100, 101, 1, 77, 102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 33, 34]
    next := #[157, 158, 159, 120, 119, 148, 149, 150, 151, 152, 153, 154, 155, 156, 139, 140, 141, 142, 143, 144, 145, 146, 147, 130, 131, 132, 133, 134, 135, 136, 137, 138, 121, 122, 123, 124, 125, 126, 127, 128, 129] }

end StreamLib.Netlist.Gen
