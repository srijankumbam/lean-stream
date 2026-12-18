import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def Pipeline2Cells0 : Array Cell := #[
  ⟨.logicNot, #[51], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[12], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[41], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[53], 1, false, false⟩,
  ⟨.mux, #[51], #[0], #[53], 1, false, false⟩,
  ⟨.mux, #[41], #[51], #[53], 1, false, false⟩,
  ⟨.logicNot, #[72], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[41], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[62], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[31], 1, false, false⟩,
  ⟨.mux, #[72], #[0], #[31], 1, false, false⟩,
  ⟨.mux, #[62], #[72], #[31], 1, false, false⟩,
  ⟨.logicOr, #[76], #[75], #[], 1, false, false⟩,
  ⟨.logicOr, #[53], #[76], #[], 1, false, false⟩,
  ⟨.mux, #[77], #[0], #[32], 1, false, false⟩,
  ⟨.logicOr, #[82], #[81], #[], 1, false, false⟩,
  ⟨.logicOr, #[31], #[82], #[], 1, false, false⟩,
  ⟨.mux, #[83], #[0], #[53], 1, false, false⟩,
  ⟨.logicAnd, #[74], #[86], #[], 1, false, false⟩,
  ⟨.mux, #[42], #[52], #[88], 1, false, false⟩,
  ⟨.mux, #[33, 34, 35, 36, 37, 38, 39, 40], #[43, 44, 45, 46, 47, 48, 49, 50], #[88], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[87], 1, false, false⟩,
  ⟨.mux, #[41], #[12], #[87], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[87], 1, false, false⟩,
  ⟨.mux, #[12], #[51], #[87], 1, false, false⟩,
  ⟨.logicAnd, #[80], #[89], #[], 1, false, false⟩,
  ⟨.mux, #[63], #[73], #[91], 1, false, false⟩,
  ⟨.mux, #[54, 55, 56, 57, 58, 59, 60, 61], #[64, 65, 66, 67, 68, 69, 70, 71], #[91], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[90], 1, false, false⟩,
  ⟨.mux, #[62], #[41], #[90], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[90], 1, false, false⟩,
  ⟨.mux, #[41], #[72], #[90], 1, false, false⟩,
  ⟨.logicOr, #[53], #[92], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[104], #[32], 1, false, false⟩,
  ⟨.mux, #[0], #[102], #[32], 1, false, false⟩,
  ⟨.mux, #[78], #[105], #[32], 1, false, false⟩,
  ⟨.mux, #[79], #[103], #[32], 1, false, false⟩,
  ⟨.logicOr, #[31], #[106], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[118], #[53], 1, false, false⟩,
  ⟨.mux, #[0], #[116], #[53], 1, false, false⟩,
  ⟨.mux, #[84], #[119], #[53], 1, false, false⟩,
  ⟨.mux, #[85], #[117], #[53], 1, false, false⟩,
  ⟨.mux, #[123], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[124], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[120], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[52], #[13], #[121], 1, false, false⟩,
  ⟨.mux, #[43, 44, 45, 46, 47, 48, 49, 50], #[3, 4, 5, 6, 7, 8, 9, 10], #[121], 8, false, false⟩,
  ⟨.mux, #[93], #[13], #[122], 1, false, false⟩,
  ⟨.mux, #[94, 95, 96, 97, 98, 99, 100, 101], #[3, 4, 5, 6, 7, 8, 9, 10], #[122], 8, false, false⟩,
  ⟨.mux, #[128], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[129], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[125], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[73], #[42], #[126], 1, false, false⟩,
  ⟨.mux, #[64, 65, 66, 67, 68, 69, 70, 71], #[33, 34, 35, 36, 37, 38, 39, 40], #[126], 8, false, false⟩,
  ⟨.mux, #[107], #[42], #[127], 1, false, false⟩,
  ⟨.mux, #[108, 109, 110, 111, 112, 113, 114, 115], #[33, 34, 35, 36, 37, 38, 39, 40], #[127], 8, false, false⟩
]

def Pipeline2 : Graph :=
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 8⟩, ⟨"s_axis_tkeep", 1⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩]
    initial := #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    cells := Pipeline2Cells0
    data := #[32, 54, 55, 56, 57, 58, 59, 60, 61, 1, 62, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    next := #[132, 143, 144, 145, 146, 147, 148, 149, 150, 131, 142, 134, 135, 136, 137, 138, 139, 140, 141, 130, 133, 153, 164, 165, 166, 167, 168, 169, 170, 171, 152, 163, 155, 156, 157, 158, 159, 160, 161, 162, 151, 154] }

end StreamLib.Netlist.Gen
