import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def Arb2Cells0 : Array Cell := #[
  ⟨.and, #[66, 66], #[60, 61], #[], 2, false, false⟩,
  ⟨.inv, #[103, 104], #[], #[], 2, false, false⟩,
  ⟨.shiftx, #[87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102], #[0, 0, 0, 63, 0, 0, 0], #[], 8, false, true⟩,
  ⟨.shiftx, #[103, 104], #[63], #[], 1, false, false⟩,
  ⟨.shiftx, #[105, 106], #[63], #[], 1, false, false⟩,
  ⟨.inv, #[60, 61], #[], #[], 2, false, false⟩,
  ⟨.and, #[60, 61], #[103, 104], #[], 2, false, false⟩,
  ⟨.logicNot, #[85], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[75], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[59], 1, false, false⟩,
  ⟨.mux, #[85], #[0], #[59], 1, false, false⟩,
  ⟨.mux, #[75], #[85], #[59], 1, false, false⟩,
  ⟨.or, #[109, 110], #[107, 108], #[], 2, false, false⟩,
  ⟨.and, #[103, 104], #[121, 122], #[], 2, false, false⟩,
  ⟨.and, #[123, 124], #[66, 66], #[], 2, false, false⟩,
  ⟨.logicAnd, #[119], #[66], #[], 1, false, false⟩,
  ⟨.logicOr, #[59], #[126], #[], 1, false, false⟩,
  ⟨.mux, #[127], #[0], #[66], 1, false, false⟩,
  ⟨.or, #[21, 22], #[132, 133], #[], 2, false, false⟩,
  ⟨.and, #[134, 135], #[105, 106], #[], 2, false, false⟩,
  ⟨.logicAnd, #[136], #[62], #[], 1, false, false⟩,
  ⟨.mux, #[76], #[86], #[138], 1, false, false⟩,
  ⟨.mux, #[67, 68, 69, 70, 71, 72, 73, 74], #[77, 78, 79, 80, 81, 82, 83, 84], #[138], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[137], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[137], 1, false, false⟩,
  ⟨.mux, #[104], #[22], #[131], 1, false, false⟩,
  ⟨.mux, #[105], #[23], #[130], 1, false, false⟩,
  ⟨.mux, #[87, 88, 89, 90, 91, 92, 93, 94], #[3, 4, 5, 6, 7, 8, 9, 10], #[130], 8, false, false⟩,
  ⟨.mux, #[106], #[24], #[131], 1, false, false⟩,
  ⟨.mux, #[103], #[21], #[130], 1, false, false⟩,
  ⟨.mux, #[95, 96, 97, 98, 99, 100, 101, 102], #[11, 12, 13, 14, 15, 16, 17, 18], #[131], 8, false, false⟩,
  ⟨.logicNot, #[143], #[], #[], 1, false, false⟩,
  ⟨.and, #[60, 61], #[139, 140], #[], 2, false, false⟩,
  ⟨.and, #[60, 61], #[141, 142], #[], 2, false, false⟩,
  ⟨.and, #[139, 140], #[64, 65], #[], 2, false, false⟩,
  ⟨.reduceOr, #[139, 140], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[139], #[], #[], 1, false, false⟩,
  ⟨.mux, #[75], #[143], #[137], 1, false, false⟩,
  ⟨.mux, #[143], #[85], #[137], 1, false, false⟩,
  ⟨.mux, #[0], #[154], #[66], 1, false, false⟩,
  ⟨.mux, #[0], #[153], #[66], 1, false, false⟩,
  ⟨.mux, #[155], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[166], #[0], #[2], 1, false, false⟩,
  ⟨.logicOr, #[126], #[175], #[], 1, false, false⟩,
  ⟨.logicAnd, #[0], #[176, 177], #[], 1, false, false⟩,
  ⟨.logicNot, #[178, 179], #[], #[], 1, false, false⟩,
  ⟨.add, #[183], #[1], #[], 2, false, false⟩,
  ⟨.mux, #[0], #[1], #[182], 1, false, false⟩,
  ⟨.shl, #[1, 0], #[183], #[], 2, true, false⟩,
  ⟨.reduceOr, #[180, 181], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[180], #[], #[], 1, false, false⟩,
  ⟨.mux, #[86], #[120], #[186], 1, false, false⟩,
  ⟨.mux, #[77, 78, 79, 80, 81, 82, 83, 84], #[111, 112, 113, 114, 115, 116, 117, 118], #[186], 8, false, false⟩,
  ⟨.mux, #[144], #[120], #[187], 1, false, false⟩,
  ⟨.mux, #[145, 146, 147, 148, 149, 150, 151, 152], #[111, 112, 113, 114, 115, 116, 117, 118], #[187], 8, false, false⟩,
  ⟨.mux, #[128], #[185], #[66], 1, false, false⟩,
  ⟨.mux, #[129], #[184], #[66], 1, false, false⟩,
  ⟨.logicAnd, #[125], #[190], #[], 1, false, false⟩,
  ⟨.logicAnd, #[62], #[192], #[], 1, false, false⟩,
  ⟨.add, #[199], #[1], #[], 2, false, false⟩,
  ⟨.shl, #[1, 1], #[193, 194], #[], 2, false, false⟩,
  ⟨.mux, #[183], #[199], #[198], 1, false, false⟩,
  ⟨.shl, #[1, 0], #[199], #[], 2, true, false⟩,
  ⟨.mux, #[218], #[0], #[2], 1, false, false⟩
]

private def Arb2Cells1 : Array Cell := #[
  ⟨.mux, #[219], #[0], #[2], 1, false, false⟩,
  ⟨.logicOr, #[59], #[220], #[], 1, false, false⟩,
  ⟨.shl, #[1, 1], #[222, 223], #[], 2, false, false⟩,
  ⟨.mux, #[196, 197], #[227, 228], #[198], 2, false, false⟩,
  ⟨.mux, #[0], #[226], #[182], 1, false, false⟩,
  ⟨.mux, #[195], #[62], #[221], 1, false, false⟩,
  ⟨.mux, #[224, 225], #[232, 233], #[198], 2, false, false⟩,
  ⟨.mux, #[0, 0], #[234, 235], #[182], 2, false, false⟩,
  ⟨.mux, #[236], #[63], #[221], 1, false, false⟩,
  ⟨.mux, #[237], #[62], #[191], 1, false, false⟩,
  ⟨.mux, #[231], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[243], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[64, 65], #[238, 239], #[182], 2, false, false⟩,
  ⟨.mux, #[240, 241], #[60, 61], #[221], 2, false, false⟩,
  ⟨.mux, #[242], #[63], #[191], 1, false, false⟩,
  ⟨.mux, #[250], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[246, 247], #[64, 65], #[221], 2, false, false⟩,
  ⟨.mux, #[248, 249], #[60, 61], #[191], 2, false, false⟩,
  ⟨.mux, #[254, 255], #[0, 0], #[2], 2, false, false⟩,
  ⟨.mux, #[252, 253], #[64, 65], #[191], 2, false, false⟩,
  ⟨.mux, #[258, 259], #[0, 0], #[2], 2, false, false⟩
]

def Arb2 : Graph :=
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 16⟩, ⟨"s_axis_tkeep", 2⟩, ⟨"s_axis_tvalid", 2⟩, ⟨"s_axis_tlast", 2⟩, ⟨"s_axis_tid", 16⟩, ⟨"s_axis_tdest", 16⟩, ⟨"s_axis_tuser", 2⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 2⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 9⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩]
    initial := #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    cells := Arb2Cells0 ++ Arb2Cells1
    data := #[130, 131, 67, 68, 69, 70, 71, 72, 73, 74, 1, 75, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    next := #[256, 257, 245, 251, 260, 261, 244, 210, 211, 212, 213, 214, 215, 216, 217, 230, 209, 201, 202, 203, 204, 205, 206, 207, 208, 229, 200, 157, 158, 159, 160, 161, 162, 163, 164, 167, 168, 169, 170, 171, 172, 173, 174, 189, 188, 156, 165] }

end StreamLib.Netlist.Gen
