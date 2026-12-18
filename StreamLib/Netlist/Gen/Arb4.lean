import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def Arb4Cells0 : Array Cell := #[
  ⟨.and, #[127, 127, 127, 127], #[116, 117, 118, 119], #[], 4, false, false⟩,
  ⟨.inv, #[180, 181, 182, 183], #[], #[], 4, false, false⟩,
  ⟨.shiftx, #[148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179], #[0, 0, 0, 121, 122, 0, 0, 0], #[], 8, false, true⟩,
  ⟨.shiftx, #[180, 181, 182, 183], #[121, 122], #[], 1, false, false⟩,
  ⟨.shiftx, #[184, 185, 186, 187], #[121, 122], #[], 1, false, false⟩,
  ⟨.inv, #[116, 117, 118, 119], #[], #[], 4, false, false⟩,
  ⟨.and, #[116, 117, 118, 119], #[180, 181, 182, 183], #[], 4, false, false⟩,
  ⟨.logicNot, #[146], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[136], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[115], 1, false, false⟩,
  ⟨.mux, #[146], #[0], #[115], 1, false, false⟩,
  ⟨.mux, #[136], #[146], #[115], 1, false, false⟩,
  ⟨.or, #[192, 193, 194, 195], #[188, 189, 190, 191], #[], 4, false, false⟩,
  ⟨.and, #[180, 181, 182, 183], #[206, 207, 208, 209], #[], 4, false, false⟩,
  ⟨.and, #[210, 211, 212, 213], #[127, 127, 127, 127], #[], 4, false, false⟩,
  ⟨.logicAnd, #[204], #[127], #[], 1, false, false⟩,
  ⟨.logicOr, #[115], #[215], #[], 1, false, false⟩,
  ⟨.mux, #[216], #[0], #[127], 1, false, false⟩,
  ⟨.or, #[39, 40, 41, 42], #[223, 224, 225, 226], #[], 4, false, false⟩,
  ⟨.and, #[227, 228, 229, 230], #[184, 185, 186, 187], #[], 4, false, false⟩,
  ⟨.logicAnd, #[231], #[120], #[], 1, false, false⟩,
  ⟨.mux, #[137], #[147], #[233], 1, false, false⟩,
  ⟨.mux, #[128, 129, 130, 131, 132, 133, 134, 135], #[138, 139, 140, 141, 142, 143, 144, 145], #[233], 8, false, false⟩,
  ⟨.mux, #[0], #[1], #[232], 1, false, false⟩,
  ⟨.mux, #[1], #[0], #[232], 1, false, false⟩,
  ⟨.mux, #[183], #[42], #[222], 1, false, false⟩,
  ⟨.mux, #[186], #[45], #[221], 1, false, false⟩,
  ⟨.mux, #[181], #[40], #[220], 1, false, false⟩,
  ⟨.mux, #[164, 165, 166, 167, 168, 169, 170, 171], #[19, 20, 21, 22, 23, 24, 25, 26], #[221], 8, false, false⟩,
  ⟨.mux, #[185], #[44], #[220], 1, false, false⟩,
  ⟨.mux, #[180], #[39], #[219], 1, false, false⟩,
  ⟨.mux, #[156, 157, 158, 159, 160, 161, 162, 163], #[11, 12, 13, 14, 15, 16, 17, 18], #[220], 8, false, false⟩,
  ⟨.mux, #[184], #[43], #[219], 1, false, false⟩,
  ⟨.mux, #[148, 149, 150, 151, 152, 153, 154, 155], #[3, 4, 5, 6, 7, 8, 9, 10], #[219], 8, false, false⟩,
  ⟨.mux, #[182], #[41], #[221], 1, false, false⟩,
  ⟨.mux, #[172, 173, 174, 175, 176, 177, 178, 179], #[27, 28, 29, 30, 31, 32, 33, 34], #[222], 8, false, false⟩,
  ⟨.mux, #[187], #[46], #[222], 1, false, false⟩,
  ⟨.logicNot, #[242], #[], #[], 1, false, false⟩,
  ⟨.and, #[116, 117, 118, 119], #[234, 235, 236, 237], #[], 4, false, false⟩,
  ⟨.and, #[116, 117, 118, 119], #[238, 239, 240, 241], #[], 4, false, false⟩,
  ⟨.and, #[234, 235, 236, 237], #[123, 124, 125, 126], #[], 4, false, false⟩,
  ⟨.reduceOr, #[234, 235], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[234], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[236], #[], #[], 1, false, false⟩,
  ⟨.reduceOr, #[234, 235, 236, 237], #[], #[], 1, false, false⟩,
  ⟨.mux, #[136], #[242], #[232], 1, false, false⟩,
  ⟨.mux, #[242], #[146], #[232], 1, false, false⟩,
  ⟨.mux, #[0], #[253], #[127], 1, false, false⟩,
  ⟨.mux, #[0], #[252], #[127], 1, false, false⟩,
  ⟨.mux, #[254], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[256], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[266], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[284], #[0], #[2], 1, false, false⟩,
  ⟨.logicOr, #[215], #[294], #[], 1, false, false⟩,
  ⟨.logicAnd, #[0], #[295, 296, 297, 298], #[], 1, false, false⟩,
  ⟨.logicNot, #[299, 300, 301, 302], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[310], 1, false, false⟩,
  ⟨.mux, #[309, 1], #[308, 0], #[307], 2, false, false⟩,
  ⟨.reduceOr, #[303, 304], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[303], #[], #[], 1, false, false⟩,
  ⟨.logicNot, #[305], #[], #[], 1, false, false⟩,
  ⟨.reduceOr, #[303, 304, 305, 306], #[], #[], 1, false, false⟩,
  ⟨.mux, #[147], #[205], #[313], 1, false, false⟩,
  ⟨.mux, #[138, 139, 140, 141, 142, 143, 144, 145], #[196, 197, 198, 199, 200, 201, 202, 203], #[313], 8, false, false⟩
]

private def Arb4Cells1 : Array Cell := #[
  ⟨.mux, #[243], #[205], #[314], 1, false, false⟩,
  ⟨.mux, #[244, 245, 246, 247, 248, 249, 250, 251], #[196, 197, 198, 199, 200, 201, 202, 203], #[314], 8, false, false⟩,
  ⟨.mux, #[217], #[312], #[127], 1, false, false⟩,
  ⟨.mux, #[218], #[311], #[127], 1, false, false⟩,
  ⟨.logicAnd, #[214], #[319], #[], 1, false, false⟩,
  ⟨.logicAnd, #[120], #[321], #[], 1, false, false⟩,
  ⟨.add, #[323, 324], #[1], #[], 3, false, false⟩,
  ⟨.shl, #[1, 0], #[323, 324], #[], 4, true, false⟩,
  ⟨.mux, #[327, 1], #[326, 0], #[325], 2, false, false⟩,
  ⟨.mux, #[347], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[348], #[0], #[2], 1, false, false⟩,
  ⟨.logicOr, #[115], #[349], #[], 1, false, false⟩,
  ⟨.add, #[358, 359], #[1], #[], 3, false, false⟩,
  ⟨.shl, #[1, 1, 1, 1], #[351, 352, 353], #[], 4, false, false⟩,
  ⟨.mux, #[323, 324], #[358, 359], #[328], 2, false, false⟩,
  ⟨.mux, #[322], #[120], #[350], 1, false, false⟩,
  ⟨.shl, #[1, 0], #[358, 359], #[], 4, true, false⟩,
  ⟨.shl, #[1, 1, 1, 1], #[363, 364, 365], #[], 4, false, false⟩,
  ⟨.mux, #[354, 355, 356, 357], #[373, 374, 375, 376], #[328], 4, false, false⟩,
  ⟨.mux, #[0, 0], #[370, 371], #[310], 2, false, false⟩,
  ⟨.mux, #[372], #[120], #[320], 1, false, false⟩,
  ⟨.mux, #[362], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[387], #[0], #[2], 1, false, false⟩,
  ⟨.mux, #[366, 367, 368, 369], #[377, 378, 379, 380], #[328], 4, false, false⟩,
  ⟨.mux, #[0, 0, 0, 0], #[381, 382, 383, 384], #[310], 4, false, false⟩,
  ⟨.mux, #[385, 386], #[121, 122], #[350], 2, false, false⟩,
  ⟨.mux, #[123, 124, 125, 126], #[390, 391, 392, 393], #[310], 4, false, false⟩,
  ⟨.mux, #[394, 395, 396, 397], #[116, 117, 118, 119], #[350], 4, false, false⟩,
  ⟨.mux, #[398, 399], #[121, 122], #[320], 2, false, false⟩,
  ⟨.mux, #[408, 409], #[0, 0], #[2], 2, false, false⟩,
  ⟨.mux, #[400, 401, 402, 403], #[123, 124, 125, 126], #[350], 4, false, false⟩,
  ⟨.mux, #[404, 405, 406, 407], #[116, 117, 118, 119], #[320], 4, false, false⟩,
  ⟨.mux, #[416, 417, 418, 419], #[0, 0, 0, 0], #[2], 4, false, false⟩,
  ⟨.mux, #[412, 413, 414, 415], #[123, 124, 125, 126], #[320], 4, false, false⟩,
  ⟨.mux, #[424, 425, 426, 427], #[0, 0, 0, 0], #[2], 4, false, false⟩
]

def Arb4 : Graph :=
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 32⟩, ⟨"s_axis_tkeep", 4⟩, ⟨"s_axis_tvalid", 4⟩, ⟨"s_axis_tlast", 4⟩, ⟨"s_axis_tid", 32⟩, ⟨"s_axis_tdest", 32⟩, ⟨"s_axis_tuser", 4⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 4⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 10⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩]
    initial := #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    cells := Arb4Cells0 ++ Arb4Cells1
    data := #[219, 220, 221, 222, 128, 129, 130, 131, 132, 133, 134, 135, 1, 136, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    next := #[420, 421, 422, 423, 389, 410, 411, 428, 429, 430, 431, 388, 339, 340, 341, 342, 343, 344, 345, 346, 361, 338, 330, 331, 332, 333, 334, 335, 336, 337, 360, 329, 276, 277, 278, 279, 280, 281, 282, 283, 267, 268, 269, 270, 271, 272, 273, 274, 257, 258, 259, 260, 261, 262, 263, 264, 285, 286, 287, 288, 289, 290, 291, 292, 317, 316, 318, 315, 275, 265, 255, 293] }

end StreamLib.Netlist.Gen
