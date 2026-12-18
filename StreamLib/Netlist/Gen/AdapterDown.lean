import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def AdapterDownCells0 : Array Cell := #[
  ⟨.logicNot, #[95], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[58], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[105], #[], #[], 1, false, false⟩,
  ⟨.mux, #[3, 4, 5, 6, 7, 8, 9, 10], #[59, 60, 61, 62, 63, 64, 65, 66], #[95], 8, false, false⟩,
  ⟨.logicNot, #[92, 93, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[36, 37, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[], #[], 1, false, false⟩,
  ⟨.logicAnd, #[105], #[108], #[], 1, false, false⟩,
  ⟨.logicOr, #[109], #[58], #[], 1, false, false⟩,
  ⟨.logicAnd, #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[119], #[], 1, true, false⟩,
  ⟨.logicAnd, #[39], #[107], #[], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[118], 1, false, false⟩,
  ⟨.mux, #[0], #[96], #[118], 1, false, false⟩,
  ⟨.mux, #[96], #[40], #[123], 1, false, false⟩,
  ⟨.mux, #[95], #[1], #[123], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[122], 1, false, false⟩,
  ⟨.mux, #[91, 92, 93, 94], #[35, 36, 37, 38], #[123], 4, false, false⟩,
  ⟨.mux, #[91, 92, 93, 94], #[36, 37, 38, 0], #[123], 4, false, false⟩,
  ⟨.mux, #[59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90], #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], #[123], 32, false, false⟩,
  ⟨.mux, #[59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90], #[11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 0, 0, 0, 0, 0, 0, 0, 0], #[123], 32, false, false⟩,
  ⟨.mux, #[120], #[1], #[123], 1, false, false⟩,
  ⟨.mux, #[0], #[40], #[122], 1, false, false⟩,
  ⟨.mux, #[97, 98, 99, 100, 101, 102, 103, 104], #[110, 111, 112, 113, 114, 115, 116, 117], #[121], 8, false, false⟩,
  ⟨.mux, #[126], #[96], #[95], 1, false, false⟩,
  ⟨.mux, #[0], #[128], #[123], 1, false, false⟩,
  ⟨.mux, #[133, 134, 135, 136], #[92, 93, 94, 0], #[95], 4, false, false⟩,
  ⟨.mux, #[169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200], #[67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 0, 0, 0, 0, 0, 0, 0, 0], #[95], 32, false, false⟩,
  ⟨.mux, #[201], #[1], #[95], 1, false, false⟩,
  ⟨.mux, #[0], #[202], #[123], 1, false, false⟩,
  ⟨.mux, #[126], #[211], #[121], 1, false, false⟩,
  ⟨.mux, #[212], #[124], #[95], 1, false, false⟩,
  ⟨.mux, #[129, 130, 131, 132], #[213, 214, 215, 216], #[121], 4, false, false⟩,
  ⟨.mux, #[137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168], #[217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248], #[121], 32, false, false⟩,
  ⟨.mux, #[120], #[249], #[121], 1, false, false⟩,
  ⟨.mux, #[250], #[125], #[95], 1, false, false⟩,
  ⟨.mux, #[127], #[252], #[121], 1, false, false⟩,
  ⟨.mux, #[289], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[106], #[290], #[121], 1, false, false⟩,
  ⟨.mux, #[291], #[0], #[2], 1, false, false⟩
]

def AdapterDown : Graph :=
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 32⟩, ⟨"s_axis_tkeep", 4⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩]
    initial := #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    cells := AdapterDownCells0
    data := #[107, 97, 98, 99, 100, 101, 102, 103, 104, 1, 105, 106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    next := #[257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 253, 254, 255, 256, 294, 251, 203, 204, 205, 206, 207, 208, 209, 210, 292, 293] }

end StreamLib.Netlist.Gen
