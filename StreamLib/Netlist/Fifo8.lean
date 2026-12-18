import StreamLib.Netlist.Basic

namespace StreamLib.Netlist

def fifo8 : Circuit :=
  -- input rst: 0..0
  -- input s_axis_tdata: 1..8
  -- input s_axis_tkeep: 9..9
  -- input s_axis_tvalid: 10..10
  -- input s_axis_tlast: 11..11
  -- input s_axis_tid: 12..19
  -- input s_axis_tdest: 20..27
  -- input s_axis_tuser: 28..28
  -- input m_axis_tready: 29..29
  -- input pause_req: 30..30
  -- registers $memory\mem[0]$585: 0..8; Q=[233, 234, 235, 236, 237, 238, 239, 240, 241]
  -- registers $memory\mem[1]$587: 9..17; Q=[242, 243, 244, 245, 246, 247, 248, 249, 250]
  -- registers $memory\mem[2]$589: 18..26; Q=[251, 252, 253, 254, 255, 256, 257, 258, 259]
  -- registers $memory\mem[3]$591: 27..35; Q=[260, 261, 262, 263, 264, 265, 266, 267, 268]
  -- registers $memory\mem[4]$593: 36..44; Q=[269, 270, 271, 272, 273, 274, 275, 276, 277]
  -- registers $memory\mem[5]$595: 45..53; Q=[278, 279, 280, 281, 282, 283, 284, 285, 286]
  -- registers $memory\mem[6]$597: 54..62; Q=[287, 288, 289, 290, 291, 292, 293, 294, 295]
  -- registers $memory\mem[7]$599: 63..71; Q=[296, 297, 298, 299, 300, 301, 302, 303, 304]
  -- registers $procdff$551: 72..75; Q=[58, 59, 60, 67]
  -- registers $procdff$552: 76..77; Q=[102, 41]
  -- registers $procdff$554: 78..86; Q=[590, 591, 592, 593, 594, 595, 596, 597, 598]
  -- registers $procdff$555: 87..95; Q=[33, 34, 35, 36, 37, 38, 39, 40, 43]
  -- registers $procdff$556: 96..99; Q=[45, 46, 47, 48]
  -- registers $procdff$557: 100..103; Q=[49, 50, 51, 52]
  -- registers $procdff$558: 104..107; Q=[54, 55, 56, 57]
  -- registers $procdff$559: 108..111; Q=[63, 64, 65, 66]
  -- registers $procdff$560: 112..112; Q=[80]
  -- registers $procdff$561: 113..113; Q=[75]
  -- registers $procdff$562: 114..114; Q=[70]
  -- registers $procdff$564: 115..115; Q=[53]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:204$eq$114 $eq
  let w0 := [Word.equal (Word.resize [(.reg 108), (.reg 109), (.reg 110), (.reg 111)] 4 false) (Word.resize [(.reg 72), (.reg 73), (.reg 74), (.reg 75)] 4 false)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:226$or$199 $or
  let w1 := Word.bitwise Expr.or (Word.resize [(.input 11)] 1 false) (Word.resize [(.reg 114)] 1 false)
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:270$logic_not$131 $logic_not
  let w2 := [.inv (Word.nonzero [(.input 11)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:314$logic_and$151 $logic_and
  let w3 := [.and (Word.nonzero [(.reg 113)]) (Word.nonzero [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:333$logic_or$173 $logic_or
  let w4 := [.or (Word.nonzero [(.reg 114)]) (Word.nonzero [(.reg 112)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:344$logic_not$177 $logic_not
  let w5 := [.inv (Word.nonzero [(.reg 113)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:349$add$185 $add
  let w6 := Word.add (Word.resize [(.reg 104), (.reg 105), (.reg 106), (.reg 107)] 4 false) (Word.resize [(.constant true)] 4 false)
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:370$sub$187 $sub
  let w7 := Word.sub (Word.resize [(.reg 104), (.reg 105), (.reg 106), (.reg 107)] 4 false) (Word.resize [(.reg 72), (.reg 73), (.reg 74), (.reg 75)] 4 false)
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:371$sub$188 $sub
  let w8 := Word.sub (Word.resize [(.reg 108), (.reg 109), (.reg 110), (.reg 111)] 4 false) (Word.resize [(.reg 72), (.reg 73), (.reg 74), (.reg 75)] 4 false)
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:392$not$193 $not
  let w9 := (Word.resize [(.reg 76), (.reg 77)] 2 false).map Expr.inv
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:399$add$198 $add
  let w10 := Word.add (Word.resize [(.reg 72), (.reg 73), (.reg 74), (.reg 75)] 4 false) (Word.resize [(.constant true)] 4 false)
  -- $auto$opt_expr.cc:728:replace_const_cells$579 $not
  let w11 := (Word.resize [(.reg 75)] 1 false).map Expr.inv
  -- $memory\mem$rdmux[0][2][0]$610 $mux
  let w12 := Word.mux (.reg 72) [(.reg 0), (.reg 1), (.reg 2), (.reg 3), (.reg 4), (.reg 5), (.reg 6), (.reg 7), (.reg 8)] [(.reg 9), (.reg 10), (.reg 11), (.reg 12), (.reg 13), (.reg 14), (.reg 15), (.reg 16), (.reg 17)]
  -- $memory\mem$rdmux[0][2][1]$613 $mux
  let w13 := Word.mux (.reg 72) [(.reg 18), (.reg 19), (.reg 20), (.reg 21), (.reg 22), (.reg 23), (.reg 24), (.reg 25), (.reg 26)] [(.reg 27), (.reg 28), (.reg 29), (.reg 30), (.reg 31), (.reg 32), (.reg 33), (.reg 34), (.reg 35)]
  -- $memory\mem$rdmux[0][2][2]$616 $mux
  let w14 := Word.mux (.reg 72) [(.reg 36), (.reg 37), (.reg 38), (.reg 39), (.reg 40), (.reg 41), (.reg 42), (.reg 43), (.reg 44)] [(.reg 45), (.reg 46), (.reg 47), (.reg 48), (.reg 49), (.reg 50), (.reg 51), (.reg 52), (.reg 53)]
  -- $memory\mem$rdmux[0][2][3]$619 $mux
  let w15 := Word.mux (.reg 72) [(.reg 54), (.reg 55), (.reg 56), (.reg 57), (.reg 58), (.reg 59), (.reg 60), (.reg 61), (.reg 62)] [(.reg 63), (.reg 64), (.reg 65), (.reg 66), (.reg 67), (.reg 68), (.reg 69), (.reg 70), (.reg 71)]
  -- $procmux$215 $mux
  let w16 := Word.mux (.input 29) [(.reg 77)] [(.constant false)]
  -- $procmux$456 $mux
  let w17 := Word.mux (.input 11) [(.constant false)] [(.constant true)]
  -- $procmux$490 $mux
  let w18 := Word.mux (.input 11) [(.constant true)] [(.constant false)]
  -- $procmux$496 $mux
  let w19 := Word.mux (.input 11) [(.reg 113)] [(.constant false)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:202$eq$113 $eq
  let w20 := [Word.equal (Word.resize [(.reg 104), (.reg 105), (.reg 106), (.reg 107)] 4 false) (Word.resize [(.reg 72), (.reg 73), (.reg 74), (Word.bit w11 0)] 4 false)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:384$logic_or$192 $logic_or
  let w21 := [.or (Word.nonzero [(.input 29)]) (Word.nonzero [(Word.bit w9 1), (.constant false)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:392$logic_or$194 $logic_or
  let w22 := [.or (Word.nonzero [(.input 29)]) (Word.nonzero [(Word.bit w9 0), (Word.bit w9 1)])]
  -- $memory\mem$rdmux[0][1][0]$604 $mux
  let w23 := Word.mux (.reg 73) [(Word.bit w12 0), (Word.bit w12 1), (Word.bit w12 2), (Word.bit w12 3), (Word.bit w12 4), (Word.bit w12 5), (Word.bit w12 6), (Word.bit w12 7), (Word.bit w12 8)] [(Word.bit w13 0), (Word.bit w13 1), (Word.bit w13 2), (Word.bit w13 3), (Word.bit w13 4), (Word.bit w13 5), (Word.bit w13 6), (Word.bit w13 7), (Word.bit w13 8)]
  -- $memory\mem$rdmux[0][1][1]$607 $mux
  let w24 := Word.mux (.reg 73) [(Word.bit w14 0), (Word.bit w14 1), (Word.bit w14 2), (Word.bit w14 3), (Word.bit w14 4), (Word.bit w14 5), (Word.bit w14 6), (Word.bit w14 7), (Word.bit w14 8)] [(Word.bit w15 0), (Word.bit w15 1), (Word.bit w15 2), (Word.bit w15 3), (Word.bit w15 4), (Word.bit w15 5), (Word.bit w15 6), (Word.bit w15 7), (Word.bit w15 8)]
  -- $procmux$223 $mux
  let w25 := Word.mux (Word.bit w0 0) [(.constant true)] [(.constant false)]
  -- $procmux$233 $mux
  let w26 := Word.mux (Word.bit w0 0) [(Word.bit w10 0), (Word.bit w10 1), (Word.bit w10 2), (Word.bit w10 3)] [(.reg 72), (.reg 73), (.reg 74), (.reg 75)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:329$logic_or$168 $logic_or
  let w27 := [.or (Word.nonzero [(Word.bit w20 0)]) (Word.nonzero [(.reg 114)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:344$logic_not$176 $logic_not
  let w28 := [.inv (Word.nonzero [(Word.bit w20 0)])]
  -- $memory\mem$rdmux[0][0][0]$601 $mux
  let w29 := Word.mux (.reg 74) [(Word.bit w23 0), (Word.bit w23 1), (Word.bit w23 2), (Word.bit w23 3), (Word.bit w23 4), (Word.bit w23 5), (Word.bit w23 6), (Word.bit w23 7), (Word.bit w23 8)] [(Word.bit w24 0), (Word.bit w24 1), (Word.bit w24 2), (Word.bit w24 3), (Word.bit w24 4), (Word.bit w24 5), (Word.bit w24 6), (Word.bit w24 7), (Word.bit w24 8)]
  -- $procmux$217 $mux
  let w30 := Word.mux (Word.bit w21 0) [(Word.bit w16 0)] [(.reg 76)]
  -- $procmux$221 $mux
  let w31 := Word.mux (Word.bit w21 0) [(.reg 76)] [(.constant false)]
  -- $procmux$231 $mux
  let w32 := Word.mux (Word.bit w21 0) [(.reg 87), (.reg 88), (.reg 89), (.reg 90), (.reg 91), (.reg 92), (.reg 93), (.reg 94), (.reg 95)] [(.reg 78), (.reg 79), (.reg 80), (.reg 81), (.reg 82), (.reg 83), (.reg 84), (.reg 85), (.reg 86)]
  -- $procmux$235 $mux
  let w33 := Word.mux (Word.bit w22 0) [(.reg 72), (.reg 73), (.reg 74), (.reg 75)] [(Word.bit w26 0), (Word.bit w26 1), (Word.bit w26 2), (Word.bit w26 3)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:219$logic_or$118 $logic_or
  let w34 := [.or (Word.nonzero [(Word.bit w28 0)]) (Word.nonzero [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:318$logic_and$162 $logic_and
  let w35 := [.and (Word.nonzero [(Word.bit w28 0)]) (Word.nonzero [(.reg 114)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:329$logic_and$169 $logic_and
  let w36 := [.and (Word.nonzero [(Word.bit w27 0)]) (Word.nonzero [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:344$logic_and$178 $logic_and
  let w37 := [.and (Word.nonzero [(Word.bit w28 0)]) (Word.nonzero [(Word.bit w5 0)])]
  -- $procmux$219 $mux
  let w38 := Word.mux (.input 0) [(Word.bit w30 0)] [(.constant false)]
  -- $procmux$225 $mux
  let w39 := Word.mux (Word.bit w22 0) [(Word.bit w31 0)] [(Word.bit w25 0)]
  -- $procmux$229 $mux
  let w40 := Word.mux (Word.bit w22 0) [(.reg 78), (.reg 79), (.reg 80), (.reg 81), (.reg 82), (.reg 83), (.reg 84), (.reg 85), (.reg 86)] [(Word.bit w29 0), (Word.bit w29 1), (Word.bit w29 2), (Word.bit w29 3), (Word.bit w29 4), (Word.bit w29 5), (Word.bit w29 6), (Word.bit w29 7), (Word.bit w29 8)]
  -- $procmux$237 $mux
  let w41 := Word.mux (.input 0) [(Word.bit w33 0), (Word.bit w33 1), (Word.bit w33 2), (Word.bit w33 3)] [(.constant false), (.constant false), (.constant false), (.constant false)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:313$logic_and$141 $logic_and
  let w42 := [.and (Word.nonzero [(Word.bit w34 0)]) (Word.nonzero [(.input 10)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:344$logic_and$179 $logic_and
  let w43 := [.and (Word.nonzero [(Word.bit w37 0)]) (Word.nonzero [(.reg 114)])]
  -- $procmux$227 $mux
  let w44 := Word.mux (.input 0) [(Word.bit w39 0)] [(.constant false)]
  -- $procmux$262 $mux
  let w45 := Word.mux (Word.bit w36 0) [(.constant true)] [(.constant false)]
  -- $procmux$272 $mux
  let w46 := Word.mux (Word.bit w36 0) [(.input 1), (.input 2), (.input 3), (.input 4), (.input 5), (.input 6), (.input 7), (.input 8), (Word.bit w1 0)] [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)]
  -- $procmux$282 $mux
  let w47 := Word.mux (Word.bit w36 0) [(.reg 104), (.reg 105), (.reg 106)] [(.constant false), (.constant false), (.constant false)]
  -- $procmux$294 $mux
  let w48 := Word.mux (Word.bit w35 0) [(.constant false)] [(.constant true)]
  -- $procmux$307 $mux
  let w49 := Word.mux (Word.bit w35 0) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(.input 1), (.input 2), (.input 3), (.input 4), (.input 5), (.input 6), (.input 7), (.input 8), (Word.bit w1 0)]
  -- $procmux$320 $mux
  let w50 := Word.mux (Word.bit w35 0) [(.constant false), (.constant false), (.constant false)] [(.reg 104), (.reg 105), (.reg 106)]
  -- $procmux$452 $mux
  let w51 := Word.mux (Word.bit w36 0) [(.constant false)] [(Word.bit w17 0)]
  -- $procmux$472 $mux
  let w52 := Word.mux (Word.bit w36 0) [(.reg 114)] [(Word.bit w4 0)]
  -- $procmux$477 $mux
  let w53 := Word.mux (Word.bit w35 0) [(.reg 114)] [(.constant false)]
  -- $procmux$492 $mux
  let w54 := Word.mux (Word.bit w36 0) [(.reg 113)] [(Word.bit w18 0)]
  -- $procmux$514 $mux
  let w55 := Word.mux (Word.bit w36 0) [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2), (Word.bit w6 3)] [(.reg 108), (.reg 109), (.reg 110), (.reg 111)]
  -- $procmux$519 $mux
  let w56 := Word.mux (Word.bit w35 0) [(.reg 108), (.reg 109), (.reg 110), (.reg 111)] [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2), (Word.bit w6 3)]
  -- $procmux$535 $mux
  let w57 := Word.mux (Word.bit w36 0) [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2), (Word.bit w6 3)] [(.reg 104), (.reg 105), (.reg 106), (.reg 107)]
  -- $procmux$540 $mux
  let w58 := Word.mux (Word.bit w35 0) [(.reg 104), (.reg 105), (.reg 106), (.reg 107)] [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2), (Word.bit w6 3)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:268$logic_and$130 $logic_and
  let w59 := [.and (Word.nonzero [(Word.bit w42 0)]) (Word.nonzero [(.constant true), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:344$logic_and$180 $logic_and
  let w60 := [.and (Word.nonzero [(Word.bit w43 0)]) (Word.nonzero [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)])]
  -- $procmux$332 $mux
  let w61 := Word.mux (.input 11) [(.constant false)] [(Word.bit w48 0)]
  -- $procmux$342 $mux
  let w62 := Word.mux (.input 11) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(Word.bit w49 0), (Word.bit w49 1), (Word.bit w49 2), (Word.bit w49 3), (Word.bit w49 4), (Word.bit w49 5), (Word.bit w49 6), (Word.bit w49 7), (Word.bit w49 8)]
  -- $procmux$352 $mux
  let w63 := Word.mux (.input 11) [(.constant false), (.constant false), (.constant false)] [(Word.bit w50 0), (Word.bit w50 1), (Word.bit w50 2)]
  -- $procmux$382 $mux
  let w64 := Word.mux (Word.bit w3 0) [(Word.bit w45 0)] [(.constant false)]
  -- $procmux$389 $mux
  let w65 := Word.mux (Word.bit w3 0) [(Word.bit w46 0), (Word.bit w46 1), (Word.bit w46 2), (Word.bit w46 3), (Word.bit w46 4), (Word.bit w46 5), (Word.bit w46 6), (Word.bit w46 7), (Word.bit w46 8)] [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)]
  -- $procmux$396 $mux
  let w66 := Word.mux (Word.bit w3 0) [(Word.bit w47 0), (Word.bit w47 1), (Word.bit w47 2)] [(.constant false), (.constant false), (.constant false)]
  -- $procmux$458 $mux
  let w67 := Word.mux (Word.bit w3 0) [(Word.bit w51 0)] [(Word.bit w17 0)]
  -- $procmux$479 $mux
  let w68 := Word.mux (.input 11) [(.reg 114)] [(Word.bit w53 0)]
  -- $procmux$498 $mux
  let w69 := Word.mux (Word.bit w3 0) [(Word.bit w54 0)] [(Word.bit w19 0)]
  -- $procmux$521 $mux
  let w70 := Word.mux (.input 11) [(.reg 108), (.reg 109), (.reg 110), (.reg 111)] [(Word.bit w56 0), (Word.bit w56 1), (Word.bit w56 2), (Word.bit w56 3)]
  -- $procmux$542 $mux
  let w71 := Word.mux (.input 11) [(.reg 104), (.reg 105), (.reg 106), (.reg 107)] [(Word.bit w58 0), (Word.bit w58 1), (Word.bit w58 2), (Word.bit w58 3)]
  -- $procmux$240 $mux
  let w72 := Word.mux (Word.bit w60 0) [(.constant false)] [(.constant true)]
  -- $procmux$247 $mux
  let w73 := Word.mux (Word.bit w60 0) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(.input 1), (.input 2), (.input 3), (.input 4), (.input 5), (.input 6), (.input 7), (.input 8), (Word.bit w1 0)]
  -- $procmux$254 $mux
  let w74 := Word.mux (Word.bit w60 0) [(.constant false), (.constant false), (.constant false)] [(.reg 104), (.reg 105), (.reg 106)]
  -- $procmux$361 $mux
  let w75 := Word.mux (Word.bit w3 0) [(.constant false)] [(Word.bit w61 0)]
  -- $procmux$368 $mux
  let w76 := Word.mux (Word.bit w3 0) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(Word.bit w62 0), (Word.bit w62 1), (Word.bit w62 2), (Word.bit w62 3), (Word.bit w62 4), (Word.bit w62 5), (Word.bit w62 6), (Word.bit w62 7), (Word.bit w62 8)]
  -- $procmux$375 $mux
  let w77 := Word.mux (Word.bit w3 0) [(.constant false), (.constant false), (.constant false)] [(Word.bit w63 0), (Word.bit w63 1), (Word.bit w63 2)]
  -- $procmux$402 $mux
  let w78 := Word.mux (Word.bit w42 0) [(.constant false)] [(Word.bit w64 0)]
  -- $procmux$406 $mux
  let w79 := Word.mux (Word.bit w42 0) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(Word.bit w65 0), (Word.bit w65 1), (Word.bit w65 2), (Word.bit w65 3), (Word.bit w65 4), (Word.bit w65 5), (Word.bit w65 6), (Word.bit w65 7), (Word.bit w65 8)]
  -- $procmux$410 $mux
  let w80 := Word.mux (Word.bit w42 0) [(.constant false), (.constant false), (.constant false)] [(Word.bit w66 0), (Word.bit w66 1), (Word.bit w66 2)]
  -- $procmux$460 $mux
  let w81 := Word.mux (Word.bit w42 0) [(.constant false)] [(Word.bit w67 0)]
  -- $procmux$468 $mux
  let w82 := Word.mux (Word.bit w60 0) [(.reg 114)] [(.constant false)]
  -- $procmux$481 $mux
  let w83 := Word.mux (Word.bit w3 0) [(Word.bit w52 0)] [(Word.bit w68 0)]
  -- $procmux$500 $mux
  let w84 := Word.mux (Word.bit w42 0) [(.reg 113)] [(Word.bit w69 0)]
  -- $procmux$505 $mux
  let w85 := Word.mux (Word.bit w59 0) [(.reg 112)] [(Word.bit w2 0)]
  -- $procmux$510 $mux
  let w86 := Word.mux (Word.bit w60 0) [(.reg 108), (.reg 109), (.reg 110), (.reg 111)] [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2), (Word.bit w6 3)]
  -- $procmux$523 $mux
  let w87 := Word.mux (Word.bit w3 0) [(Word.bit w55 0), (Word.bit w55 1), (Word.bit w55 2), (Word.bit w55 3)] [(Word.bit w70 0), (Word.bit w70 1), (Word.bit w70 2), (Word.bit w70 3)]
  -- $procmux$531 $mux
  let w88 := Word.mux (Word.bit w60 0) [(.reg 104), (.reg 105), (.reg 106), (.reg 107)] [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2), (Word.bit w6 3)]
  -- $procmux$544 $mux
  let w89 := Word.mux (Word.bit w3 0) [(Word.bit w57 0), (Word.bit w57 1), (Word.bit w57 2), (Word.bit w57 3)] [(Word.bit w71 0), (Word.bit w71 1), (Word.bit w71 2), (Word.bit w71 3)]
  -- $auto$memory_map.cc:95:addr_decode$636 $eq
  let w90 := [Word.equal (Word.resize [(Word.bit w80 0)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$638 $eq
  let w91 := [Word.equal (Word.resize [(Word.bit w80 1)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$640 $eq
  let w92 := [Word.equal (Word.resize [(Word.bit w80 2)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$672 $eq
  let w93 := [Word.equal (Word.resize [(Word.bit w80 0)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$698 $eq
  let w94 := [Word.equal (Word.resize [(Word.bit w80 1)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$746 $eq
  let w95 := [Word.equal (Word.resize [(Word.bit w80 2)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $procmux$414 $mux
  let w96 := Word.mux (Word.bit w42 0) [(.constant false)] [(Word.bit w75 0)]
  -- $procmux$418 $mux
  let w97 := Word.mux (Word.bit w42 0) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(Word.bit w76 0), (Word.bit w76 1), (Word.bit w76 2), (Word.bit w76 3), (Word.bit w76 4), (Word.bit w76 5), (Word.bit w76 6), (Word.bit w76 7), (Word.bit w76 8)]
  -- $procmux$422 $mux
  let w98 := Word.mux (Word.bit w42 0) [(.constant false), (.constant false), (.constant false)] [(Word.bit w77 0), (Word.bit w77 1), (Word.bit w77 2)]
  -- $procmux$426 $mux
  let w99 := Word.mux (Word.bit w42 0) [(Word.bit w72 0)] [(.constant false)]
  -- $procmux$430 $mux
  let w100 := Word.mux (Word.bit w42 0) [(Word.bit w73 0), (Word.bit w73 1), (Word.bit w73 2), (Word.bit w73 3), (Word.bit w73 4), (Word.bit w73 5), (Word.bit w73 6), (Word.bit w73 7), (Word.bit w73 8)] [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)]
  -- $procmux$434 $mux
  let w101 := Word.mux (Word.bit w42 0) [(Word.bit w74 0), (Word.bit w74 1), (Word.bit w74 2)] [(.constant false), (.constant false), (.constant false)]
  -- $procmux$463 $mux
  let w102 := Word.mux (.input 0) [(Word.bit w81 0)] [(.constant false)]
  -- $procmux$483 $mux
  let w103 := Word.mux (Word.bit w42 0) [(Word.bit w82 0)] [(Word.bit w83 0)]
  -- $procmux$503 $mux
  let w104 := Word.mux (.input 0) [(Word.bit w84 0)] [(.constant false)]
  -- $procmux$507 $mux
  let w105 := Word.mux (.input 0) [(Word.bit w85 0)] [(.constant false)]
  -- $procmux$525 $mux
  let w106 := Word.mux (Word.bit w42 0) [(Word.bit w86 0), (Word.bit w86 1), (Word.bit w86 2), (Word.bit w86 3)] [(Word.bit w87 0), (Word.bit w87 1), (Word.bit w87 2), (Word.bit w87 3)]
  -- $procmux$546 $mux
  let w107 := Word.mux (Word.bit w42 0) [(Word.bit w88 0), (Word.bit w88 1), (Word.bit w88 2), (Word.bit w88 3)] [(Word.bit w89 0), (Word.bit w89 1), (Word.bit w89 2), (Word.bit w89 3)]
  -- $auto$memory_map.cc:100:addr_decode$642 $and
  let w108 := Word.bitwise Expr.and (Word.resize [(Word.bit w91 0)] 1 false) (Word.resize [(Word.bit w92 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$700 $and
  let w109 := Word.bitwise Expr.and (Word.resize [(Word.bit w94 0)] 1 false) (Word.resize [(Word.bit w92 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$748 $and
  let w110 := Word.bitwise Expr.and (Word.resize [(Word.bit w91 0)] 1 false) (Word.resize [(Word.bit w95 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$792 $and
  let w111 := Word.bitwise Expr.and (Word.resize [(Word.bit w94 0)] 1 false) (Word.resize [(Word.bit w95 0)] 1 false)
  -- $auto$memory_map.cc:95:addr_decode$622 $eq
  let w112 := [Word.equal (Word.resize [(Word.bit w98 0)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$624 $eq
  let w113 := [Word.equal (Word.resize [(Word.bit w98 1)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$626 $eq
  let w114 := [Word.equal (Word.resize [(Word.bit w98 2)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$650 $eq
  let w115 := [Word.equal (Word.resize [(Word.bit w101 0)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$652 $eq
  let w116 := [Word.equal (Word.resize [(Word.bit w101 1)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$654 $eq
  let w117 := [Word.equal (Word.resize [(Word.bit w101 2)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$664 $eq
  let w118 := [Word.equal (Word.resize [(Word.bit w98 0)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$680 $eq
  let w119 := [Word.equal (Word.resize [(Word.bit w101 0)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$688 $eq
  let w120 := [Word.equal (Word.resize [(Word.bit w98 1)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$708 $eq
  let w121 := [Word.equal (Word.resize [(Word.bit w101 1)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$736 $eq
  let w122 := [Word.equal (Word.resize [(Word.bit w98 2)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$756 $eq
  let w123 := [Word.equal (Word.resize [(Word.bit w101 2)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $procmux$486 $mux
  let w124 := Word.mux (.input 0) [(Word.bit w103 0)] [(.constant false)]
  -- $procmux$528 $mux
  let w125 := Word.mux (.input 0) [(Word.bit w106 0), (Word.bit w106 1), (Word.bit w106 2), (Word.bit w106 3)] [(.constant false), (.constant false), (.constant false), (.constant false)]
  -- $procmux$549 $mux
  let w126 := Word.mux (.input 0) [(Word.bit w107 0), (Word.bit w107 1), (Word.bit w107 2), (Word.bit w107 3)] [(.constant false), (.constant false), (.constant false), (.constant false)]
  -- $auto$memory_map.cc:100:addr_decode$628 $and
  let w127 := Word.bitwise Expr.and (Word.resize [(Word.bit w113 0)] 1 false) (Word.resize [(Word.bit w114 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$644 $and
  let w128 := Word.bitwise Expr.and (Word.resize [(Word.bit w90 0)] 1 false) (Word.resize [(Word.bit w108 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$656 $and
  let w129 := Word.bitwise Expr.and (Word.resize [(Word.bit w116 0)] 1 false) (Word.resize [(Word.bit w117 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$674 $and
  let w130 := Word.bitwise Expr.and (Word.resize [(Word.bit w93 0)] 1 false) (Word.resize [(Word.bit w108 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$690 $and
  let w131 := Word.bitwise Expr.and (Word.resize [(Word.bit w120 0)] 1 false) (Word.resize [(Word.bit w114 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$702 $and
  let w132 := Word.bitwise Expr.and (Word.resize [(Word.bit w90 0)] 1 false) (Word.resize [(Word.bit w109 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$710 $and
  let w133 := Word.bitwise Expr.and (Word.resize [(Word.bit w121 0)] 1 false) (Word.resize [(Word.bit w117 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$724 $and
  let w134 := Word.bitwise Expr.and (Word.resize [(Word.bit w93 0)] 1 false) (Word.resize [(Word.bit w109 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$738 $and
  let w135 := Word.bitwise Expr.and (Word.resize [(Word.bit w113 0)] 1 false) (Word.resize [(Word.bit w122 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$750 $and
  let w136 := Word.bitwise Expr.and (Word.resize [(Word.bit w90 0)] 1 false) (Word.resize [(Word.bit w110 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$758 $and
  let w137 := Word.bitwise Expr.and (Word.resize [(Word.bit w116 0)] 1 false) (Word.resize [(Word.bit w123 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$772 $and
  let w138 := Word.bitwise Expr.and (Word.resize [(Word.bit w93 0)] 1 false) (Word.resize [(Word.bit w110 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$784 $and
  let w139 := Word.bitwise Expr.and (Word.resize [(Word.bit w120 0)] 1 false) (Word.resize [(Word.bit w122 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$794 $and
  let w140 := Word.bitwise Expr.and (Word.resize [(Word.bit w90 0)] 1 false) (Word.resize [(Word.bit w111 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$800 $and
  let w141 := Word.bitwise Expr.and (Word.resize [(Word.bit w121 0)] 1 false) (Word.resize [(Word.bit w123 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$814 $and
  let w142 := Word.bitwise Expr.and (Word.resize [(Word.bit w93 0)] 1 false) (Word.resize [(Word.bit w111 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$630 $and
  let w143 := Word.bitwise Expr.and (Word.resize [(Word.bit w112 0)] 1 false) (Word.resize [(Word.bit w127 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$658 $and
  let w144 := Word.bitwise Expr.and (Word.resize [(Word.bit w115 0)] 1 false) (Word.resize [(Word.bit w129 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$666 $and
  let w145 := Word.bitwise Expr.and (Word.resize [(Word.bit w118 0)] 1 false) (Word.resize [(Word.bit w127 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$682 $and
  let w146 := Word.bitwise Expr.and (Word.resize [(Word.bit w119 0)] 1 false) (Word.resize [(Word.bit w129 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$692 $and
  let w147 := Word.bitwise Expr.and (Word.resize [(Word.bit w112 0)] 1 false) (Word.resize [(Word.bit w131 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$712 $and
  let w148 := Word.bitwise Expr.and (Word.resize [(Word.bit w115 0)] 1 false) (Word.resize [(Word.bit w133 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$718 $and
  let w149 := Word.bitwise Expr.and (Word.resize [(Word.bit w118 0)] 1 false) (Word.resize [(Word.bit w131 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$730 $and
  let w150 := Word.bitwise Expr.and (Word.resize [(Word.bit w119 0)] 1 false) (Word.resize [(Word.bit w133 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$740 $and
  let w151 := Word.bitwise Expr.and (Word.resize [(Word.bit w112 0)] 1 false) (Word.resize [(Word.bit w135 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$760 $and
  let w152 := Word.bitwise Expr.and (Word.resize [(Word.bit w115 0)] 1 false) (Word.resize [(Word.bit w137 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$766 $and
  let w153 := Word.bitwise Expr.and (Word.resize [(Word.bit w118 0)] 1 false) (Word.resize [(Word.bit w135 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$778 $and
  let w154 := Word.bitwise Expr.and (Word.resize [(Word.bit w119 0)] 1 false) (Word.resize [(Word.bit w137 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$786 $and
  let w155 := Word.bitwise Expr.and (Word.resize [(Word.bit w112 0)] 1 false) (Word.resize [(Word.bit w139 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$802 $and
  let w156 := Word.bitwise Expr.and (Word.resize [(Word.bit w115 0)] 1 false) (Word.resize [(Word.bit w141 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$808 $and
  let w157 := Word.bitwise Expr.and (Word.resize [(Word.bit w118 0)] 1 false) (Word.resize [(Word.bit w139 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$820 $and
  let w158 := Word.bitwise Expr.and (Word.resize [(Word.bit w119 0)] 1 false) (Word.resize [(Word.bit w141 0)] 1 false)
  -- $memory\mem$wren[0][1][0]$646 $and
  let w159 := Word.bitwise Expr.and (Word.resize [(Word.bit w128 0)] 1 false) (Word.resize [(Word.bit w78 0)] 1 false)
  -- $memory\mem$wren[1][1][0]$676 $and
  let w160 := Word.bitwise Expr.and (Word.resize [(Word.bit w130 0)] 1 false) (Word.resize [(Word.bit w78 0)] 1 false)
  -- $memory\mem$wren[2][1][0]$704 $and
  let w161 := Word.bitwise Expr.and (Word.resize [(Word.bit w132 0)] 1 false) (Word.resize [(Word.bit w78 0)] 1 false)
  -- $memory\mem$wren[3][1][0]$726 $and
  let w162 := Word.bitwise Expr.and (Word.resize [(Word.bit w134 0)] 1 false) (Word.resize [(Word.bit w78 0)] 1 false)
  -- $memory\mem$wren[4][1][0]$752 $and
  let w163 := Word.bitwise Expr.and (Word.resize [(Word.bit w136 0)] 1 false) (Word.resize [(Word.bit w78 0)] 1 false)
  -- $memory\mem$wren[5][1][0]$774 $and
  let w164 := Word.bitwise Expr.and (Word.resize [(Word.bit w138 0)] 1 false) (Word.resize [(Word.bit w78 0)] 1 false)
  -- $memory\mem$wren[6][1][0]$796 $and
  let w165 := Word.bitwise Expr.and (Word.resize [(Word.bit w140 0)] 1 false) (Word.resize [(Word.bit w78 0)] 1 false)
  -- $memory\mem$wren[7][1][0]$816 $and
  let w166 := Word.bitwise Expr.and (Word.resize [(Word.bit w142 0)] 1 false) (Word.resize [(Word.bit w78 0)] 1 false)
  -- $memory\mem$wren[0][0][0]$632 $and
  let w167 := Word.bitwise Expr.and (Word.resize [(Word.bit w143 0)] 1 false) (Word.resize [(Word.bit w96 0)] 1 false)
  -- $memory\mem$wren[0][2][0]$660 $and
  let w168 := Word.bitwise Expr.and (Word.resize [(Word.bit w144 0)] 1 false) (Word.resize [(Word.bit w99 0)] 1 false)
  -- $memory\mem$wren[1][0][0]$668 $and
  let w169 := Word.bitwise Expr.and (Word.resize [(Word.bit w145 0)] 1 false) (Word.resize [(Word.bit w96 0)] 1 false)
  -- $memory\mem$wren[1][2][0]$684 $and
  let w170 := Word.bitwise Expr.and (Word.resize [(Word.bit w146 0)] 1 false) (Word.resize [(Word.bit w99 0)] 1 false)
  -- $memory\mem$wren[2][0][0]$694 $and
  let w171 := Word.bitwise Expr.and (Word.resize [(Word.bit w147 0)] 1 false) (Word.resize [(Word.bit w96 0)] 1 false)
  -- $memory\mem$wren[2][2][0]$714 $and
  let w172 := Word.bitwise Expr.and (Word.resize [(Word.bit w148 0)] 1 false) (Word.resize [(Word.bit w99 0)] 1 false)
  -- $memory\mem$wren[3][0][0]$720 $and
  let w173 := Word.bitwise Expr.and (Word.resize [(Word.bit w149 0)] 1 false) (Word.resize [(Word.bit w96 0)] 1 false)
  -- $memory\mem$wren[3][2][0]$732 $and
  let w174 := Word.bitwise Expr.and (Word.resize [(Word.bit w150 0)] 1 false) (Word.resize [(Word.bit w99 0)] 1 false)
  -- $memory\mem$wren[4][0][0]$742 $and
  let w175 := Word.bitwise Expr.and (Word.resize [(Word.bit w151 0)] 1 false) (Word.resize [(Word.bit w96 0)] 1 false)
  -- $memory\mem$wren[4][2][0]$762 $and
  let w176 := Word.bitwise Expr.and (Word.resize [(Word.bit w152 0)] 1 false) (Word.resize [(Word.bit w99 0)] 1 false)
  -- $memory\mem$wren[5][0][0]$768 $and
  let w177 := Word.bitwise Expr.and (Word.resize [(Word.bit w153 0)] 1 false) (Word.resize [(Word.bit w96 0)] 1 false)
  -- $memory\mem$wren[5][2][0]$780 $and
  let w178 := Word.bitwise Expr.and (Word.resize [(Word.bit w154 0)] 1 false) (Word.resize [(Word.bit w99 0)] 1 false)
  -- $memory\mem$wren[6][0][0]$788 $and
  let w179 := Word.bitwise Expr.and (Word.resize [(Word.bit w155 0)] 1 false) (Word.resize [(Word.bit w96 0)] 1 false)
  -- $memory\mem$wren[6][2][0]$804 $and
  let w180 := Word.bitwise Expr.and (Word.resize [(Word.bit w156 0)] 1 false) (Word.resize [(Word.bit w99 0)] 1 false)
  -- $memory\mem$wren[7][0][0]$810 $and
  let w181 := Word.bitwise Expr.and (Word.resize [(Word.bit w157 0)] 1 false) (Word.resize [(Word.bit w96 0)] 1 false)
  -- $memory\mem$wren[7][2][0]$822 $and
  let w182 := Word.bitwise Expr.and (Word.resize [(Word.bit w158 0)] 1 false) (Word.resize [(Word.bit w99 0)] 1 false)
  -- $memory\mem$wrmux[0][0][0]$634 $mux
  let w183 := Word.mux (Word.bit w167 0) [(.reg 0), (.reg 1), (.reg 2), (.reg 3), (.reg 4), (.reg 5), (.reg 6), (.reg 7), (.reg 8)] [(Word.bit w97 0), (Word.bit w97 1), (Word.bit w97 2), (Word.bit w97 3), (Word.bit w97 4), (Word.bit w97 5), (Word.bit w97 6), (Word.bit w97 7), (Word.bit w97 8)]
  -- $memory\mem$wrmux[1][0][0]$670 $mux
  let w184 := Word.mux (Word.bit w169 0) [(.reg 9), (.reg 10), (.reg 11), (.reg 12), (.reg 13), (.reg 14), (.reg 15), (.reg 16), (.reg 17)] [(Word.bit w97 0), (Word.bit w97 1), (Word.bit w97 2), (Word.bit w97 3), (Word.bit w97 4), (Word.bit w97 5), (Word.bit w97 6), (Word.bit w97 7), (Word.bit w97 8)]
  -- $memory\mem$wrmux[2][0][0]$696 $mux
  let w185 := Word.mux (Word.bit w171 0) [(.reg 18), (.reg 19), (.reg 20), (.reg 21), (.reg 22), (.reg 23), (.reg 24), (.reg 25), (.reg 26)] [(Word.bit w97 0), (Word.bit w97 1), (Word.bit w97 2), (Word.bit w97 3), (Word.bit w97 4), (Word.bit w97 5), (Word.bit w97 6), (Word.bit w97 7), (Word.bit w97 8)]
  -- $memory\mem$wrmux[3][0][0]$722 $mux
  let w186 := Word.mux (Word.bit w173 0) [(.reg 27), (.reg 28), (.reg 29), (.reg 30), (.reg 31), (.reg 32), (.reg 33), (.reg 34), (.reg 35)] [(Word.bit w97 0), (Word.bit w97 1), (Word.bit w97 2), (Word.bit w97 3), (Word.bit w97 4), (Word.bit w97 5), (Word.bit w97 6), (Word.bit w97 7), (Word.bit w97 8)]
  -- $memory\mem$wrmux[4][0][0]$744 $mux
  let w187 := Word.mux (Word.bit w175 0) [(.reg 36), (.reg 37), (.reg 38), (.reg 39), (.reg 40), (.reg 41), (.reg 42), (.reg 43), (.reg 44)] [(Word.bit w97 0), (Word.bit w97 1), (Word.bit w97 2), (Word.bit w97 3), (Word.bit w97 4), (Word.bit w97 5), (Word.bit w97 6), (Word.bit w97 7), (Word.bit w97 8)]
  -- $memory\mem$wrmux[5][0][0]$770 $mux
  let w188 := Word.mux (Word.bit w177 0) [(.reg 45), (.reg 46), (.reg 47), (.reg 48), (.reg 49), (.reg 50), (.reg 51), (.reg 52), (.reg 53)] [(Word.bit w97 0), (Word.bit w97 1), (Word.bit w97 2), (Word.bit w97 3), (Word.bit w97 4), (Word.bit w97 5), (Word.bit w97 6), (Word.bit w97 7), (Word.bit w97 8)]
  -- $memory\mem$wrmux[6][0][0]$790 $mux
  let w189 := Word.mux (Word.bit w179 0) [(.reg 54), (.reg 55), (.reg 56), (.reg 57), (.reg 58), (.reg 59), (.reg 60), (.reg 61), (.reg 62)] [(Word.bit w97 0), (Word.bit w97 1), (Word.bit w97 2), (Word.bit w97 3), (Word.bit w97 4), (Word.bit w97 5), (Word.bit w97 6), (Word.bit w97 7), (Word.bit w97 8)]
  -- $memory\mem$wrmux[7][0][0]$812 $mux
  let w190 := Word.mux (Word.bit w181 0) [(.reg 63), (.reg 64), (.reg 65), (.reg 66), (.reg 67), (.reg 68), (.reg 69), (.reg 70), (.reg 71)] [(Word.bit w97 0), (Word.bit w97 1), (Word.bit w97 2), (Word.bit w97 3), (Word.bit w97 4), (Word.bit w97 5), (Word.bit w97 6), (Word.bit w97 7), (Word.bit w97 8)]
  -- $memory\mem$wrmux[0][1][0]$648 $mux
  let w191 := Word.mux (Word.bit w159 0) [(Word.bit w183 0), (Word.bit w183 1), (Word.bit w183 2), (Word.bit w183 3), (Word.bit w183 4), (Word.bit w183 5), (Word.bit w183 6), (Word.bit w183 7), (Word.bit w183 8)] [(Word.bit w79 0), (Word.bit w79 1), (Word.bit w79 2), (Word.bit w79 3), (Word.bit w79 4), (Word.bit w79 5), (Word.bit w79 6), (Word.bit w79 7), (Word.bit w79 8)]
  -- $memory\mem$wrmux[1][1][0]$678 $mux
  let w192 := Word.mux (Word.bit w160 0) [(Word.bit w184 0), (Word.bit w184 1), (Word.bit w184 2), (Word.bit w184 3), (Word.bit w184 4), (Word.bit w184 5), (Word.bit w184 6), (Word.bit w184 7), (Word.bit w184 8)] [(Word.bit w79 0), (Word.bit w79 1), (Word.bit w79 2), (Word.bit w79 3), (Word.bit w79 4), (Word.bit w79 5), (Word.bit w79 6), (Word.bit w79 7), (Word.bit w79 8)]
  -- $memory\mem$wrmux[2][1][0]$706 $mux
  let w193 := Word.mux (Word.bit w161 0) [(Word.bit w185 0), (Word.bit w185 1), (Word.bit w185 2), (Word.bit w185 3), (Word.bit w185 4), (Word.bit w185 5), (Word.bit w185 6), (Word.bit w185 7), (Word.bit w185 8)] [(Word.bit w79 0), (Word.bit w79 1), (Word.bit w79 2), (Word.bit w79 3), (Word.bit w79 4), (Word.bit w79 5), (Word.bit w79 6), (Word.bit w79 7), (Word.bit w79 8)]
  -- $memory\mem$wrmux[3][1][0]$728 $mux
  let w194 := Word.mux (Word.bit w162 0) [(Word.bit w186 0), (Word.bit w186 1), (Word.bit w186 2), (Word.bit w186 3), (Word.bit w186 4), (Word.bit w186 5), (Word.bit w186 6), (Word.bit w186 7), (Word.bit w186 8)] [(Word.bit w79 0), (Word.bit w79 1), (Word.bit w79 2), (Word.bit w79 3), (Word.bit w79 4), (Word.bit w79 5), (Word.bit w79 6), (Word.bit w79 7), (Word.bit w79 8)]
  -- $memory\mem$wrmux[4][1][0]$754 $mux
  let w195 := Word.mux (Word.bit w163 0) [(Word.bit w187 0), (Word.bit w187 1), (Word.bit w187 2), (Word.bit w187 3), (Word.bit w187 4), (Word.bit w187 5), (Word.bit w187 6), (Word.bit w187 7), (Word.bit w187 8)] [(Word.bit w79 0), (Word.bit w79 1), (Word.bit w79 2), (Word.bit w79 3), (Word.bit w79 4), (Word.bit w79 5), (Word.bit w79 6), (Word.bit w79 7), (Word.bit w79 8)]
  -- $memory\mem$wrmux[5][1][0]$776 $mux
  let w196 := Word.mux (Word.bit w164 0) [(Word.bit w188 0), (Word.bit w188 1), (Word.bit w188 2), (Word.bit w188 3), (Word.bit w188 4), (Word.bit w188 5), (Word.bit w188 6), (Word.bit w188 7), (Word.bit w188 8)] [(Word.bit w79 0), (Word.bit w79 1), (Word.bit w79 2), (Word.bit w79 3), (Word.bit w79 4), (Word.bit w79 5), (Word.bit w79 6), (Word.bit w79 7), (Word.bit w79 8)]
  -- $memory\mem$wrmux[6][1][0]$798 $mux
  let w197 := Word.mux (Word.bit w165 0) [(Word.bit w189 0), (Word.bit w189 1), (Word.bit w189 2), (Word.bit w189 3), (Word.bit w189 4), (Word.bit w189 5), (Word.bit w189 6), (Word.bit w189 7), (Word.bit w189 8)] [(Word.bit w79 0), (Word.bit w79 1), (Word.bit w79 2), (Word.bit w79 3), (Word.bit w79 4), (Word.bit w79 5), (Word.bit w79 6), (Word.bit w79 7), (Word.bit w79 8)]
  -- $memory\mem$wrmux[7][1][0]$818 $mux
  let w198 := Word.mux (Word.bit w166 0) [(Word.bit w190 0), (Word.bit w190 1), (Word.bit w190 2), (Word.bit w190 3), (Word.bit w190 4), (Word.bit w190 5), (Word.bit w190 6), (Word.bit w190 7), (Word.bit w190 8)] [(Word.bit w79 0), (Word.bit w79 1), (Word.bit w79 2), (Word.bit w79 3), (Word.bit w79 4), (Word.bit w79 5), (Word.bit w79 6), (Word.bit w79 7), (Word.bit w79 8)]
  -- $memory\mem$wrmux[0][2][0]$662 $mux
  let w199 := Word.mux (Word.bit w168 0) [(Word.bit w191 0), (Word.bit w191 1), (Word.bit w191 2), (Word.bit w191 3), (Word.bit w191 4), (Word.bit w191 5), (Word.bit w191 6), (Word.bit w191 7), (Word.bit w191 8)] [(Word.bit w100 0), (Word.bit w100 1), (Word.bit w100 2), (Word.bit w100 3), (Word.bit w100 4), (Word.bit w100 5), (Word.bit w100 6), (Word.bit w100 7), (Word.bit w100 8)]
  -- $memory\mem$wrmux[1][2][0]$686 $mux
  let w200 := Word.mux (Word.bit w170 0) [(Word.bit w192 0), (Word.bit w192 1), (Word.bit w192 2), (Word.bit w192 3), (Word.bit w192 4), (Word.bit w192 5), (Word.bit w192 6), (Word.bit w192 7), (Word.bit w192 8)] [(Word.bit w100 0), (Word.bit w100 1), (Word.bit w100 2), (Word.bit w100 3), (Word.bit w100 4), (Word.bit w100 5), (Word.bit w100 6), (Word.bit w100 7), (Word.bit w100 8)]
  -- $memory\mem$wrmux[2][2][0]$716 $mux
  let w201 := Word.mux (Word.bit w172 0) [(Word.bit w193 0), (Word.bit w193 1), (Word.bit w193 2), (Word.bit w193 3), (Word.bit w193 4), (Word.bit w193 5), (Word.bit w193 6), (Word.bit w193 7), (Word.bit w193 8)] [(Word.bit w100 0), (Word.bit w100 1), (Word.bit w100 2), (Word.bit w100 3), (Word.bit w100 4), (Word.bit w100 5), (Word.bit w100 6), (Word.bit w100 7), (Word.bit w100 8)]
  -- $memory\mem$wrmux[3][2][0]$734 $mux
  let w202 := Word.mux (Word.bit w174 0) [(Word.bit w194 0), (Word.bit w194 1), (Word.bit w194 2), (Word.bit w194 3), (Word.bit w194 4), (Word.bit w194 5), (Word.bit w194 6), (Word.bit w194 7), (Word.bit w194 8)] [(Word.bit w100 0), (Word.bit w100 1), (Word.bit w100 2), (Word.bit w100 3), (Word.bit w100 4), (Word.bit w100 5), (Word.bit w100 6), (Word.bit w100 7), (Word.bit w100 8)]
  -- $memory\mem$wrmux[4][2][0]$764 $mux
  let w203 := Word.mux (Word.bit w176 0) [(Word.bit w195 0), (Word.bit w195 1), (Word.bit w195 2), (Word.bit w195 3), (Word.bit w195 4), (Word.bit w195 5), (Word.bit w195 6), (Word.bit w195 7), (Word.bit w195 8)] [(Word.bit w100 0), (Word.bit w100 1), (Word.bit w100 2), (Word.bit w100 3), (Word.bit w100 4), (Word.bit w100 5), (Word.bit w100 6), (Word.bit w100 7), (Word.bit w100 8)]
  -- $memory\mem$wrmux[5][2][0]$782 $mux
  let w204 := Word.mux (Word.bit w178 0) [(Word.bit w196 0), (Word.bit w196 1), (Word.bit w196 2), (Word.bit w196 3), (Word.bit w196 4), (Word.bit w196 5), (Word.bit w196 6), (Word.bit w196 7), (Word.bit w196 8)] [(Word.bit w100 0), (Word.bit w100 1), (Word.bit w100 2), (Word.bit w100 3), (Word.bit w100 4), (Word.bit w100 5), (Word.bit w100 6), (Word.bit w100 7), (Word.bit w100 8)]
  -- $memory\mem$wrmux[6][2][0]$806 $mux
  let w205 := Word.mux (Word.bit w180 0) [(Word.bit w197 0), (Word.bit w197 1), (Word.bit w197 2), (Word.bit w197 3), (Word.bit w197 4), (Word.bit w197 5), (Word.bit w197 6), (Word.bit w197 7), (Word.bit w197 8)] [(Word.bit w100 0), (Word.bit w100 1), (Word.bit w100 2), (Word.bit w100 3), (Word.bit w100 4), (Word.bit w100 5), (Word.bit w100 6), (Word.bit w100 7), (Word.bit w100 8)]
  -- $memory\mem$wrmux[7][2][0]$824 $mux
  let w206 := Word.mux (Word.bit w182 0) [(Word.bit w198 0), (Word.bit w198 1), (Word.bit w198 2), (Word.bit w198 3), (Word.bit w198 4), (Word.bit w198 5), (Word.bit w198 6), (Word.bit w198 7), (Word.bit w198 8)] [(Word.bit w100 0), (Word.bit w100 1), (Word.bit w100 2), (Word.bit w100 3), (Word.bit w100 4), (Word.bit w100 5), (Word.bit w100 6), (Word.bit w100 7), (Word.bit w100 8)]
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 8⟩, ⟨"s_axis_tkeep", 1⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩, ⟨"pause_req", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩, ⟨"pause_ack", 1⟩, ⟨"status_depth", 4⟩, ⟨"status_depth_commit", 4⟩, ⟨"status_overflow", 1⟩, ⟨"status_bad_frame", 1⟩, ⟨"status_good_frame", 1⟩]
    initial := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    data := [(Word.bit w34 0), (.reg 87), (.reg 88), (.reg 89), (.reg 90), (.reg 91), (.reg 92), (.reg 93), (.reg 94), (.constant true), (.reg 77), (.reg 95), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.reg 96), (.reg 97), (.reg 98), (.reg 99), (.reg 100), (.reg 101), (.reg 102), (.reg 103), (.reg 115), (.constant false), (.constant false)]
    next := [(Word.bit w199 0), (Word.bit w199 1), (Word.bit w199 2), (Word.bit w199 3), (Word.bit w199 4), (Word.bit w199 5), (Word.bit w199 6), (Word.bit w199 7), (Word.bit w199 8), (Word.bit w200 0), (Word.bit w200 1), (Word.bit w200 2), (Word.bit w200 3), (Word.bit w200 4), (Word.bit w200 5), (Word.bit w200 6), (Word.bit w200 7), (Word.bit w200 8), (Word.bit w201 0), (Word.bit w201 1), (Word.bit w201 2), (Word.bit w201 3), (Word.bit w201 4), (Word.bit w201 5), (Word.bit w201 6), (Word.bit w201 7), (Word.bit w201 8), (Word.bit w202 0), (Word.bit w202 1), (Word.bit w202 2), (Word.bit w202 3), (Word.bit w202 4), (Word.bit w202 5), (Word.bit w202 6), (Word.bit w202 7), (Word.bit w202 8), (Word.bit w203 0), (Word.bit w203 1), (Word.bit w203 2), (Word.bit w203 3), (Word.bit w203 4), (Word.bit w203 5), (Word.bit w203 6), (Word.bit w203 7), (Word.bit w203 8), (Word.bit w204 0), (Word.bit w204 1), (Word.bit w204 2), (Word.bit w204 3), (Word.bit w204 4), (Word.bit w204 5), (Word.bit w204 6), (Word.bit w204 7), (Word.bit w204 8), (Word.bit w205 0), (Word.bit w205 1), (Word.bit w205 2), (Word.bit w205 3), (Word.bit w205 4), (Word.bit w205 5), (Word.bit w205 6), (Word.bit w205 7), (Word.bit w205 8), (Word.bit w206 0), (Word.bit w206 1), (Word.bit w206 2), (Word.bit w206 3), (Word.bit w206 4), (Word.bit w206 5), (Word.bit w206 6), (Word.bit w206 7), (Word.bit w206 8), (Word.bit w41 0), (Word.bit w41 1), (Word.bit w41 2), (Word.bit w41 3), (Word.bit w44 0), (Word.bit w38 0), (Word.bit w40 0), (Word.bit w40 1), (Word.bit w40 2), (Word.bit w40 3), (Word.bit w40 4), (Word.bit w40 5), (Word.bit w40 6), (Word.bit w40 7), (Word.bit w40 8), (Word.bit w32 0), (Word.bit w32 1), (Word.bit w32 2), (Word.bit w32 3), (Word.bit w32 4), (Word.bit w32 5), (Word.bit w32 6), (Word.bit w32 7), (Word.bit w32 8), (Word.bit w7 0), (Word.bit w7 1), (Word.bit w7 2), (Word.bit w7 3), (Word.bit w8 0), (Word.bit w8 1), (Word.bit w8 2), (Word.bit w8 3), (Word.bit w126 0), (Word.bit w126 1), (Word.bit w126 2), (Word.bit w126 3), (Word.bit w125 0), (Word.bit w125 1), (Word.bit w125 2), (Word.bit w125 3), (Word.bit w105 0), (Word.bit w104 0), (Word.bit w124 0), (Word.bit w102 0)] }

end StreamLib.Netlist
