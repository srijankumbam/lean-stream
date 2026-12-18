import StreamLib.Netlist.Basic

namespace StreamLib.Netlist

def fifo4 : Circuit :=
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
  -- registers $memory\mem[0]$585: 0..8; Q=[155, 156, 157, 158, 159, 160, 161, 162, 163]
  -- registers $memory\mem[1]$587: 9..17; Q=[164, 165, 166, 167, 168, 169, 170, 171, 172]
  -- registers $memory\mem[2]$589: 18..26; Q=[173, 174, 175, 176, 177, 178, 179, 180, 181]
  -- registers $memory\mem[3]$591: 27..35; Q=[182, 183, 184, 185, 186, 187, 188, 189, 190]
  -- registers $procdff$551: 36..38; Q=[55, 56, 62]
  -- registers $procdff$552: 39..40; Q=[94, 41]
  -- registers $procdff$554: 41..49; Q=[355, 356, 357, 358, 359, 360, 361, 362, 363]
  -- registers $procdff$555: 50..58; Q=[33, 34, 35, 36, 37, 38, 39, 40, 43]
  -- registers $procdff$556: 59..61; Q=[45, 46, 47]
  -- registers $procdff$557: 62..64; Q=[48, 49, 50]
  -- registers $procdff$558: 65..67; Q=[52, 53, 54]
  -- registers $procdff$559: 68..70; Q=[59, 60, 61]
  -- registers $procdff$560: 71..71; Q=[75]
  -- registers $procdff$561: 72..72; Q=[70]
  -- registers $procdff$562: 73..73; Q=[65]
  -- registers $procdff$564: 74..74; Q=[51]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:204$eq$114 $eq
  let w0 := [Word.equal (Word.resize [(.reg 68), (.reg 69), (.reg 70)] 3 false) (Word.resize [(.reg 36), (.reg 37), (.reg 38)] 3 false)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:226$or$199 $or
  let w1 := Word.bitwise Expr.or (Word.resize [(.input 11)] 1 false) (Word.resize [(.reg 73)] 1 false)
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:270$logic_not$131 $logic_not
  let w2 := [.inv (Word.nonzero [(.input 11)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:314$logic_and$151 $logic_and
  let w3 := [.and (Word.nonzero [(.reg 72)]) (Word.nonzero [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:333$logic_or$173 $logic_or
  let w4 := [.or (Word.nonzero [(.reg 73)]) (Word.nonzero [(.reg 71)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:344$logic_not$177 $logic_not
  let w5 := [.inv (Word.nonzero [(.reg 72)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:349$add$185 $add
  let w6 := Word.add (Word.resize [(.reg 65), (.reg 66), (.reg 67)] 3 false) (Word.resize [(.constant true)] 3 false)
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:370$sub$187 $sub
  let w7 := Word.sub (Word.resize [(.reg 65), (.reg 66), (.reg 67)] 3 false) (Word.resize [(.reg 36), (.reg 37), (.reg 38)] 3 false)
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:371$sub$188 $sub
  let w8 := Word.sub (Word.resize [(.reg 68), (.reg 69), (.reg 70)] 3 false) (Word.resize [(.reg 36), (.reg 37), (.reg 38)] 3 false)
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:392$not$193 $not
  let w9 := (Word.resize [(.reg 39), (.reg 40)] 2 false).map Expr.inv
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:399$add$198 $add
  let w10 := Word.add (Word.resize [(.reg 36), (.reg 37), (.reg 38)] 3 false) (Word.resize [(.constant true)] 3 false)
  -- $auto$opt_expr.cc:728:replace_const_cells$579 $not
  let w11 := (Word.resize [(.reg 38)] 1 false).map Expr.inv
  -- $memory\mem$rdmux[0][1][0]$596 $mux
  let w12 := Word.mux (.reg 36) [(.reg 0), (.reg 1), (.reg 2), (.reg 3), (.reg 4), (.reg 5), (.reg 6), (.reg 7), (.reg 8)] [(.reg 9), (.reg 10), (.reg 11), (.reg 12), (.reg 13), (.reg 14), (.reg 15), (.reg 16), (.reg 17)]
  -- $memory\mem$rdmux[0][1][1]$599 $mux
  let w13 := Word.mux (.reg 36) [(.reg 18), (.reg 19), (.reg 20), (.reg 21), (.reg 22), (.reg 23), (.reg 24), (.reg 25), (.reg 26)] [(.reg 27), (.reg 28), (.reg 29), (.reg 30), (.reg 31), (.reg 32), (.reg 33), (.reg 34), (.reg 35)]
  -- $procmux$215 $mux
  let w14 := Word.mux (.input 29) [(.reg 40)] [(.constant false)]
  -- $procmux$456 $mux
  let w15 := Word.mux (.input 11) [(.constant false)] [(.constant true)]
  -- $procmux$490 $mux
  let w16 := Word.mux (.input 11) [(.constant true)] [(.constant false)]
  -- $procmux$496 $mux
  let w17 := Word.mux (.input 11) [(.reg 72)] [(.constant false)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:202$eq$113 $eq
  let w18 := [Word.equal (Word.resize [(.reg 65), (.reg 66), (.reg 67)] 3 false) (Word.resize [(.reg 36), (.reg 37), (Word.bit w11 0)] 3 false)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:384$logic_or$192 $logic_or
  let w19 := [.or (Word.nonzero [(.input 29)]) (Word.nonzero [(Word.bit w9 1), (.constant false)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:392$logic_or$194 $logic_or
  let w20 := [.or (Word.nonzero [(.input 29)]) (Word.nonzero [(Word.bit w9 0), (Word.bit w9 1)])]
  -- $memory\mem$rdmux[0][0][0]$593 $mux
  let w21 := Word.mux (.reg 37) [(Word.bit w12 0), (Word.bit w12 1), (Word.bit w12 2), (Word.bit w12 3), (Word.bit w12 4), (Word.bit w12 5), (Word.bit w12 6), (Word.bit w12 7), (Word.bit w12 8)] [(Word.bit w13 0), (Word.bit w13 1), (Word.bit w13 2), (Word.bit w13 3), (Word.bit w13 4), (Word.bit w13 5), (Word.bit w13 6), (Word.bit w13 7), (Word.bit w13 8)]
  -- $procmux$223 $mux
  let w22 := Word.mux (Word.bit w0 0) [(.constant true)] [(.constant false)]
  -- $procmux$233 $mux
  let w23 := Word.mux (Word.bit w0 0) [(Word.bit w10 0), (Word.bit w10 1), (Word.bit w10 2)] [(.reg 36), (.reg 37), (.reg 38)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:329$logic_or$168 $logic_or
  let w24 := [.or (Word.nonzero [(Word.bit w18 0)]) (Word.nonzero [(.reg 73)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:344$logic_not$176 $logic_not
  let w25 := [.inv (Word.nonzero [(Word.bit w18 0)])]
  -- $procmux$217 $mux
  let w26 := Word.mux (Word.bit w19 0) [(Word.bit w14 0)] [(.reg 39)]
  -- $procmux$221 $mux
  let w27 := Word.mux (Word.bit w19 0) [(.reg 39)] [(.constant false)]
  -- $procmux$229 $mux
  let w28 := Word.mux (Word.bit w20 0) [(.reg 41), (.reg 42), (.reg 43), (.reg 44), (.reg 45), (.reg 46), (.reg 47), (.reg 48), (.reg 49)] [(Word.bit w21 0), (Word.bit w21 1), (Word.bit w21 2), (Word.bit w21 3), (Word.bit w21 4), (Word.bit w21 5), (Word.bit w21 6), (Word.bit w21 7), (Word.bit w21 8)]
  -- $procmux$231 $mux
  let w29 := Word.mux (Word.bit w19 0) [(.reg 50), (.reg 51), (.reg 52), (.reg 53), (.reg 54), (.reg 55), (.reg 56), (.reg 57), (.reg 58)] [(.reg 41), (.reg 42), (.reg 43), (.reg 44), (.reg 45), (.reg 46), (.reg 47), (.reg 48), (.reg 49)]
  -- $procmux$235 $mux
  let w30 := Word.mux (Word.bit w20 0) [(.reg 36), (.reg 37), (.reg 38)] [(Word.bit w23 0), (Word.bit w23 1), (Word.bit w23 2)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:219$logic_or$118 $logic_or
  let w31 := [.or (Word.nonzero [(Word.bit w25 0)]) (Word.nonzero [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:318$logic_and$162 $logic_and
  let w32 := [.and (Word.nonzero [(Word.bit w25 0)]) (Word.nonzero [(.reg 73)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:329$logic_and$169 $logic_and
  let w33 := [.and (Word.nonzero [(Word.bit w24 0)]) (Word.nonzero [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:344$logic_and$178 $logic_and
  let w34 := [.and (Word.nonzero [(Word.bit w25 0)]) (Word.nonzero [(Word.bit w5 0)])]
  -- $procmux$219 $mux
  let w35 := Word.mux (.input 0) [(Word.bit w26 0)] [(.constant false)]
  -- $procmux$225 $mux
  let w36 := Word.mux (Word.bit w20 0) [(Word.bit w27 0)] [(Word.bit w22 0)]
  -- $procmux$237 $mux
  let w37 := Word.mux (.input 0) [(Word.bit w30 0), (Word.bit w30 1), (Word.bit w30 2)] [(.constant false), (.constant false), (.constant false)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:313$logic_and$141 $logic_and
  let w38 := [.and (Word.nonzero [(Word.bit w31 0)]) (Word.nonzero [(.input 10)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:344$logic_and$179 $logic_and
  let w39 := [.and (Word.nonzero [(Word.bit w34 0)]) (Word.nonzero [(.reg 73)])]
  -- $procmux$227 $mux
  let w40 := Word.mux (.input 0) [(Word.bit w36 0)] [(.constant false)]
  -- $procmux$262 $mux
  let w41 := Word.mux (Word.bit w33 0) [(.constant true)] [(.constant false)]
  -- $procmux$272 $mux
  let w42 := Word.mux (Word.bit w33 0) [(.input 1), (.input 2), (.input 3), (.input 4), (.input 5), (.input 6), (.input 7), (.input 8), (Word.bit w1 0)] [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)]
  -- $procmux$282 $mux
  let w43 := Word.mux (Word.bit w33 0) [(.reg 65), (.reg 66)] [(.constant false), (.constant false)]
  -- $procmux$294 $mux
  let w44 := Word.mux (Word.bit w32 0) [(.constant false)] [(.constant true)]
  -- $procmux$307 $mux
  let w45 := Word.mux (Word.bit w32 0) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(.input 1), (.input 2), (.input 3), (.input 4), (.input 5), (.input 6), (.input 7), (.input 8), (Word.bit w1 0)]
  -- $procmux$320 $mux
  let w46 := Word.mux (Word.bit w32 0) [(.constant false), (.constant false)] [(.reg 65), (.reg 66)]
  -- $procmux$452 $mux
  let w47 := Word.mux (Word.bit w33 0) [(.constant false)] [(Word.bit w15 0)]
  -- $procmux$472 $mux
  let w48 := Word.mux (Word.bit w33 0) [(.reg 73)] [(Word.bit w4 0)]
  -- $procmux$477 $mux
  let w49 := Word.mux (Word.bit w32 0) [(.reg 73)] [(.constant false)]
  -- $procmux$492 $mux
  let w50 := Word.mux (Word.bit w33 0) [(.reg 72)] [(Word.bit w16 0)]
  -- $procmux$514 $mux
  let w51 := Word.mux (Word.bit w33 0) [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2)] [(.reg 68), (.reg 69), (.reg 70)]
  -- $procmux$519 $mux
  let w52 := Word.mux (Word.bit w32 0) [(.reg 68), (.reg 69), (.reg 70)] [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2)]
  -- $procmux$535 $mux
  let w53 := Word.mux (Word.bit w33 0) [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2)] [(.reg 65), (.reg 66), (.reg 67)]
  -- $procmux$540 $mux
  let w54 := Word.mux (Word.bit w32 0) [(.reg 65), (.reg 66), (.reg 67)] [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:268$logic_and$130 $logic_and
  let w55 := [.and (Word.nonzero [(Word.bit w38 0)]) (Word.nonzero [(.constant true), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_fifo.v:344$logic_and$180 $logic_and
  let w56 := [.and (Word.nonzero [(Word.bit w39 0)]) (Word.nonzero [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)])]
  -- $procmux$332 $mux
  let w57 := Word.mux (.input 11) [(.constant false)] [(Word.bit w44 0)]
  -- $procmux$342 $mux
  let w58 := Word.mux (.input 11) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(Word.bit w45 0), (Word.bit w45 1), (Word.bit w45 2), (Word.bit w45 3), (Word.bit w45 4), (Word.bit w45 5), (Word.bit w45 6), (Word.bit w45 7), (Word.bit w45 8)]
  -- $procmux$352 $mux
  let w59 := Word.mux (.input 11) [(.constant false), (.constant false)] [(Word.bit w46 0), (Word.bit w46 1)]
  -- $procmux$382 $mux
  let w60 := Word.mux (Word.bit w3 0) [(Word.bit w41 0)] [(.constant false)]
  -- $procmux$389 $mux
  let w61 := Word.mux (Word.bit w3 0) [(Word.bit w42 0), (Word.bit w42 1), (Word.bit w42 2), (Word.bit w42 3), (Word.bit w42 4), (Word.bit w42 5), (Word.bit w42 6), (Word.bit w42 7), (Word.bit w42 8)] [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)]
  -- $procmux$396 $mux
  let w62 := Word.mux (Word.bit w3 0) [(Word.bit w43 0), (Word.bit w43 1)] [(.constant false), (.constant false)]
  -- $procmux$458 $mux
  let w63 := Word.mux (Word.bit w3 0) [(Word.bit w47 0)] [(Word.bit w15 0)]
  -- $procmux$479 $mux
  let w64 := Word.mux (.input 11) [(.reg 73)] [(Word.bit w49 0)]
  -- $procmux$498 $mux
  let w65 := Word.mux (Word.bit w3 0) [(Word.bit w50 0)] [(Word.bit w17 0)]
  -- $procmux$521 $mux
  let w66 := Word.mux (.input 11) [(.reg 68), (.reg 69), (.reg 70)] [(Word.bit w52 0), (Word.bit w52 1), (Word.bit w52 2)]
  -- $procmux$542 $mux
  let w67 := Word.mux (.input 11) [(.reg 65), (.reg 66), (.reg 67)] [(Word.bit w54 0), (Word.bit w54 1), (Word.bit w54 2)]
  -- $procmux$240 $mux
  let w68 := Word.mux (Word.bit w56 0) [(.constant false)] [(.constant true)]
  -- $procmux$247 $mux
  let w69 := Word.mux (Word.bit w56 0) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(.input 1), (.input 2), (.input 3), (.input 4), (.input 5), (.input 6), (.input 7), (.input 8), (Word.bit w1 0)]
  -- $procmux$254 $mux
  let w70 := Word.mux (Word.bit w56 0) [(.constant false), (.constant false)] [(.reg 65), (.reg 66)]
  -- $procmux$361 $mux
  let w71 := Word.mux (Word.bit w3 0) [(.constant false)] [(Word.bit w57 0)]
  -- $procmux$368 $mux
  let w72 := Word.mux (Word.bit w3 0) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(Word.bit w58 0), (Word.bit w58 1), (Word.bit w58 2), (Word.bit w58 3), (Word.bit w58 4), (Word.bit w58 5), (Word.bit w58 6), (Word.bit w58 7), (Word.bit w58 8)]
  -- $procmux$375 $mux
  let w73 := Word.mux (Word.bit w3 0) [(.constant false), (.constant false)] [(Word.bit w59 0), (Word.bit w59 1)]
  -- $procmux$402 $mux
  let w74 := Word.mux (Word.bit w38 0) [(.constant false)] [(Word.bit w60 0)]
  -- $procmux$406 $mux
  let w75 := Word.mux (Word.bit w38 0) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(Word.bit w61 0), (Word.bit w61 1), (Word.bit w61 2), (Word.bit w61 3), (Word.bit w61 4), (Word.bit w61 5), (Word.bit w61 6), (Word.bit w61 7), (Word.bit w61 8)]
  -- $procmux$410 $mux
  let w76 := Word.mux (Word.bit w38 0) [(.constant false), (.constant false)] [(Word.bit w62 0), (Word.bit w62 1)]
  -- $procmux$460 $mux
  let w77 := Word.mux (Word.bit w38 0) [(.constant false)] [(Word.bit w63 0)]
  -- $procmux$468 $mux
  let w78 := Word.mux (Word.bit w56 0) [(.reg 73)] [(.constant false)]
  -- $procmux$481 $mux
  let w79 := Word.mux (Word.bit w3 0) [(Word.bit w48 0)] [(Word.bit w64 0)]
  -- $procmux$500 $mux
  let w80 := Word.mux (Word.bit w38 0) [(.reg 72)] [(Word.bit w65 0)]
  -- $procmux$505 $mux
  let w81 := Word.mux (Word.bit w55 0) [(.reg 71)] [(Word.bit w2 0)]
  -- $procmux$510 $mux
  let w82 := Word.mux (Word.bit w56 0) [(.reg 68), (.reg 69), (.reg 70)] [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2)]
  -- $procmux$523 $mux
  let w83 := Word.mux (Word.bit w3 0) [(Word.bit w51 0), (Word.bit w51 1), (Word.bit w51 2)] [(Word.bit w66 0), (Word.bit w66 1), (Word.bit w66 2)]
  -- $procmux$531 $mux
  let w84 := Word.mux (Word.bit w56 0) [(.reg 65), (.reg 66), (.reg 67)] [(Word.bit w6 0), (Word.bit w6 1), (Word.bit w6 2)]
  -- $procmux$544 $mux
  let w85 := Word.mux (Word.bit w3 0) [(Word.bit w53 0), (Word.bit w53 1), (Word.bit w53 2)] [(Word.bit w67 0), (Word.bit w67 1), (Word.bit w67 2)]
  -- $auto$memory_map.cc:95:addr_decode$612 $eq
  let w86 := [Word.equal (Word.resize [(Word.bit w76 0)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$614 $eq
  let w87 := [Word.equal (Word.resize [(Word.bit w76 1)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$640 $eq
  let w88 := [Word.equal (Word.resize [(Word.bit w76 0)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$664 $eq
  let w89 := [Word.equal (Word.resize [(Word.bit w76 1)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $procmux$414 $mux
  let w90 := Word.mux (Word.bit w38 0) [(.constant false)] [(Word.bit w71 0)]
  -- $procmux$418 $mux
  let w91 := Word.mux (Word.bit w38 0) [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)] [(Word.bit w72 0), (Word.bit w72 1), (Word.bit w72 2), (Word.bit w72 3), (Word.bit w72 4), (Word.bit w72 5), (Word.bit w72 6), (Word.bit w72 7), (Word.bit w72 8)]
  -- $procmux$422 $mux
  let w92 := Word.mux (Word.bit w38 0) [(.constant false), (.constant false)] [(Word.bit w73 0), (Word.bit w73 1)]
  -- $procmux$426 $mux
  let w93 := Word.mux (Word.bit w38 0) [(Word.bit w68 0)] [(.constant false)]
  -- $procmux$430 $mux
  let w94 := Word.mux (Word.bit w38 0) [(Word.bit w69 0), (Word.bit w69 1), (Word.bit w69 2), (Word.bit w69 3), (Word.bit w69 4), (Word.bit w69 5), (Word.bit w69 6), (Word.bit w69 7), (Word.bit w69 8)] [(.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)]
  -- $procmux$434 $mux
  let w95 := Word.mux (Word.bit w38 0) [(Word.bit w70 0), (Word.bit w70 1)] [(.constant false), (.constant false)]
  -- $procmux$463 $mux
  let w96 := Word.mux (.input 0) [(Word.bit w77 0)] [(.constant false)]
  -- $procmux$483 $mux
  let w97 := Word.mux (Word.bit w38 0) [(Word.bit w78 0)] [(Word.bit w79 0)]
  -- $procmux$503 $mux
  let w98 := Word.mux (.input 0) [(Word.bit w80 0)] [(.constant false)]
  -- $procmux$507 $mux
  let w99 := Word.mux (.input 0) [(Word.bit w81 0)] [(.constant false)]
  -- $procmux$525 $mux
  let w100 := Word.mux (Word.bit w38 0) [(Word.bit w82 0), (Word.bit w82 1), (Word.bit w82 2)] [(Word.bit w83 0), (Word.bit w83 1), (Word.bit w83 2)]
  -- $procmux$546 $mux
  let w101 := Word.mux (Word.bit w38 0) [(Word.bit w84 0), (Word.bit w84 1), (Word.bit w84 2)] [(Word.bit w85 0), (Word.bit w85 1), (Word.bit w85 2)]
  -- $auto$memory_map.cc:100:addr_decode$616 $and
  let w102 := Word.bitwise Expr.and (Word.resize [(Word.bit w86 0)] 1 false) (Word.resize [(Word.bit w87 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$642 $and
  let w103 := Word.bitwise Expr.and (Word.resize [(Word.bit w88 0)] 1 false) (Word.resize [(Word.bit w87 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$666 $and
  let w104 := Word.bitwise Expr.and (Word.resize [(Word.bit w86 0)] 1 false) (Word.resize [(Word.bit w89 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$686 $and
  let w105 := Word.bitwise Expr.and (Word.resize [(Word.bit w88 0)] 1 false) (Word.resize [(Word.bit w89 0)] 1 false)
  -- $auto$memory_map.cc:95:addr_decode$602 $eq
  let w106 := [Word.equal (Word.resize [(Word.bit w92 0)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$604 $eq
  let w107 := [Word.equal (Word.resize [(Word.bit w92 1)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$622 $eq
  let w108 := [Word.equal (Word.resize [(Word.bit w95 0)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$624 $eq
  let w109 := [Word.equal (Word.resize [(Word.bit w95 1)] 1 false) (Word.resize [(.constant false)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$632 $eq
  let w110 := [Word.equal (Word.resize [(Word.bit w92 0)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$648 $eq
  let w111 := [Word.equal (Word.resize [(Word.bit w95 0)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$656 $eq
  let w112 := [Word.equal (Word.resize [(Word.bit w92 1)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $auto$memory_map.cc:95:addr_decode$672 $eq
  let w113 := [Word.equal (Word.resize [(Word.bit w95 1)] 1 false) (Word.resize [(.constant true)] 1 false)]
  -- $procmux$486 $mux
  let w114 := Word.mux (.input 0) [(Word.bit w97 0)] [(.constant false)]
  -- $procmux$528 $mux
  let w115 := Word.mux (.input 0) [(Word.bit w100 0), (Word.bit w100 1), (Word.bit w100 2)] [(.constant false), (.constant false), (.constant false)]
  -- $procmux$549 $mux
  let w116 := Word.mux (.input 0) [(Word.bit w101 0), (Word.bit w101 1), (Word.bit w101 2)] [(.constant false), (.constant false), (.constant false)]
  -- $auto$memory_map.cc:100:addr_decode$606 $and
  let w117 := Word.bitwise Expr.and (Word.resize [(Word.bit w106 0)] 1 false) (Word.resize [(Word.bit w107 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$626 $and
  let w118 := Word.bitwise Expr.and (Word.resize [(Word.bit w108 0)] 1 false) (Word.resize [(Word.bit w109 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$634 $and
  let w119 := Word.bitwise Expr.and (Word.resize [(Word.bit w110 0)] 1 false) (Word.resize [(Word.bit w107 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$650 $and
  let w120 := Word.bitwise Expr.and (Word.resize [(Word.bit w111 0)] 1 false) (Word.resize [(Word.bit w109 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$658 $and
  let w121 := Word.bitwise Expr.and (Word.resize [(Word.bit w106 0)] 1 false) (Word.resize [(Word.bit w112 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$674 $and
  let w122 := Word.bitwise Expr.and (Word.resize [(Word.bit w108 0)] 1 false) (Word.resize [(Word.bit w113 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$680 $and
  let w123 := Word.bitwise Expr.and (Word.resize [(Word.bit w110 0)] 1 false) (Word.resize [(Word.bit w112 0)] 1 false)
  -- $auto$memory_map.cc:100:addr_decode$692 $and
  let w124 := Word.bitwise Expr.and (Word.resize [(Word.bit w111 0)] 1 false) (Word.resize [(Word.bit w113 0)] 1 false)
  -- $memory\mem$wren[0][1][0]$618 $and
  let w125 := Word.bitwise Expr.and (Word.resize [(Word.bit w102 0)] 1 false) (Word.resize [(Word.bit w74 0)] 1 false)
  -- $memory\mem$wren[1][1][0]$644 $and
  let w126 := Word.bitwise Expr.and (Word.resize [(Word.bit w103 0)] 1 false) (Word.resize [(Word.bit w74 0)] 1 false)
  -- $memory\mem$wren[2][1][0]$668 $and
  let w127 := Word.bitwise Expr.and (Word.resize [(Word.bit w104 0)] 1 false) (Word.resize [(Word.bit w74 0)] 1 false)
  -- $memory\mem$wren[3][1][0]$688 $and
  let w128 := Word.bitwise Expr.and (Word.resize [(Word.bit w105 0)] 1 false) (Word.resize [(Word.bit w74 0)] 1 false)
  -- $memory\mem$wren[0][0][0]$608 $and
  let w129 := Word.bitwise Expr.and (Word.resize [(Word.bit w117 0)] 1 false) (Word.resize [(Word.bit w90 0)] 1 false)
  -- $memory\mem$wren[0][2][0]$628 $and
  let w130 := Word.bitwise Expr.and (Word.resize [(Word.bit w118 0)] 1 false) (Word.resize [(Word.bit w93 0)] 1 false)
  -- $memory\mem$wren[1][0][0]$636 $and
  let w131 := Word.bitwise Expr.and (Word.resize [(Word.bit w119 0)] 1 false) (Word.resize [(Word.bit w90 0)] 1 false)
  -- $memory\mem$wren[1][2][0]$652 $and
  let w132 := Word.bitwise Expr.and (Word.resize [(Word.bit w120 0)] 1 false) (Word.resize [(Word.bit w93 0)] 1 false)
  -- $memory\mem$wren[2][0][0]$660 $and
  let w133 := Word.bitwise Expr.and (Word.resize [(Word.bit w121 0)] 1 false) (Word.resize [(Word.bit w90 0)] 1 false)
  -- $memory\mem$wren[2][2][0]$676 $and
  let w134 := Word.bitwise Expr.and (Word.resize [(Word.bit w122 0)] 1 false) (Word.resize [(Word.bit w93 0)] 1 false)
  -- $memory\mem$wren[3][0][0]$682 $and
  let w135 := Word.bitwise Expr.and (Word.resize [(Word.bit w123 0)] 1 false) (Word.resize [(Word.bit w90 0)] 1 false)
  -- $memory\mem$wren[3][2][0]$694 $and
  let w136 := Word.bitwise Expr.and (Word.resize [(Word.bit w124 0)] 1 false) (Word.resize [(Word.bit w93 0)] 1 false)
  -- $memory\mem$wrmux[0][0][0]$610 $mux
  let w137 := Word.mux (Word.bit w129 0) [(.reg 0), (.reg 1), (.reg 2), (.reg 3), (.reg 4), (.reg 5), (.reg 6), (.reg 7), (.reg 8)] [(Word.bit w91 0), (Word.bit w91 1), (Word.bit w91 2), (Word.bit w91 3), (Word.bit w91 4), (Word.bit w91 5), (Word.bit w91 6), (Word.bit w91 7), (Word.bit w91 8)]
  -- $memory\mem$wrmux[1][0][0]$638 $mux
  let w138 := Word.mux (Word.bit w131 0) [(.reg 9), (.reg 10), (.reg 11), (.reg 12), (.reg 13), (.reg 14), (.reg 15), (.reg 16), (.reg 17)] [(Word.bit w91 0), (Word.bit w91 1), (Word.bit w91 2), (Word.bit w91 3), (Word.bit w91 4), (Word.bit w91 5), (Word.bit w91 6), (Word.bit w91 7), (Word.bit w91 8)]
  -- $memory\mem$wrmux[2][0][0]$662 $mux
  let w139 := Word.mux (Word.bit w133 0) [(.reg 18), (.reg 19), (.reg 20), (.reg 21), (.reg 22), (.reg 23), (.reg 24), (.reg 25), (.reg 26)] [(Word.bit w91 0), (Word.bit w91 1), (Word.bit w91 2), (Word.bit w91 3), (Word.bit w91 4), (Word.bit w91 5), (Word.bit w91 6), (Word.bit w91 7), (Word.bit w91 8)]
  -- $memory\mem$wrmux[3][0][0]$684 $mux
  let w140 := Word.mux (Word.bit w135 0) [(.reg 27), (.reg 28), (.reg 29), (.reg 30), (.reg 31), (.reg 32), (.reg 33), (.reg 34), (.reg 35)] [(Word.bit w91 0), (Word.bit w91 1), (Word.bit w91 2), (Word.bit w91 3), (Word.bit w91 4), (Word.bit w91 5), (Word.bit w91 6), (Word.bit w91 7), (Word.bit w91 8)]
  -- $memory\mem$wrmux[0][1][0]$620 $mux
  let w141 := Word.mux (Word.bit w125 0) [(Word.bit w137 0), (Word.bit w137 1), (Word.bit w137 2), (Word.bit w137 3), (Word.bit w137 4), (Word.bit w137 5), (Word.bit w137 6), (Word.bit w137 7), (Word.bit w137 8)] [(Word.bit w75 0), (Word.bit w75 1), (Word.bit w75 2), (Word.bit w75 3), (Word.bit w75 4), (Word.bit w75 5), (Word.bit w75 6), (Word.bit w75 7), (Word.bit w75 8)]
  -- $memory\mem$wrmux[1][1][0]$646 $mux
  let w142 := Word.mux (Word.bit w126 0) [(Word.bit w138 0), (Word.bit w138 1), (Word.bit w138 2), (Word.bit w138 3), (Word.bit w138 4), (Word.bit w138 5), (Word.bit w138 6), (Word.bit w138 7), (Word.bit w138 8)] [(Word.bit w75 0), (Word.bit w75 1), (Word.bit w75 2), (Word.bit w75 3), (Word.bit w75 4), (Word.bit w75 5), (Word.bit w75 6), (Word.bit w75 7), (Word.bit w75 8)]
  -- $memory\mem$wrmux[2][1][0]$670 $mux
  let w143 := Word.mux (Word.bit w127 0) [(Word.bit w139 0), (Word.bit w139 1), (Word.bit w139 2), (Word.bit w139 3), (Word.bit w139 4), (Word.bit w139 5), (Word.bit w139 6), (Word.bit w139 7), (Word.bit w139 8)] [(Word.bit w75 0), (Word.bit w75 1), (Word.bit w75 2), (Word.bit w75 3), (Word.bit w75 4), (Word.bit w75 5), (Word.bit w75 6), (Word.bit w75 7), (Word.bit w75 8)]
  -- $memory\mem$wrmux[3][1][0]$690 $mux
  let w144 := Word.mux (Word.bit w128 0) [(Word.bit w140 0), (Word.bit w140 1), (Word.bit w140 2), (Word.bit w140 3), (Word.bit w140 4), (Word.bit w140 5), (Word.bit w140 6), (Word.bit w140 7), (Word.bit w140 8)] [(Word.bit w75 0), (Word.bit w75 1), (Word.bit w75 2), (Word.bit w75 3), (Word.bit w75 4), (Word.bit w75 5), (Word.bit w75 6), (Word.bit w75 7), (Word.bit w75 8)]
  -- $memory\mem$wrmux[0][2][0]$630 $mux
  let w145 := Word.mux (Word.bit w130 0) [(Word.bit w141 0), (Word.bit w141 1), (Word.bit w141 2), (Word.bit w141 3), (Word.bit w141 4), (Word.bit w141 5), (Word.bit w141 6), (Word.bit w141 7), (Word.bit w141 8)] [(Word.bit w94 0), (Word.bit w94 1), (Word.bit w94 2), (Word.bit w94 3), (Word.bit w94 4), (Word.bit w94 5), (Word.bit w94 6), (Word.bit w94 7), (Word.bit w94 8)]
  -- $memory\mem$wrmux[1][2][0]$654 $mux
  let w146 := Word.mux (Word.bit w132 0) [(Word.bit w142 0), (Word.bit w142 1), (Word.bit w142 2), (Word.bit w142 3), (Word.bit w142 4), (Word.bit w142 5), (Word.bit w142 6), (Word.bit w142 7), (Word.bit w142 8)] [(Word.bit w94 0), (Word.bit w94 1), (Word.bit w94 2), (Word.bit w94 3), (Word.bit w94 4), (Word.bit w94 5), (Word.bit w94 6), (Word.bit w94 7), (Word.bit w94 8)]
  -- $memory\mem$wrmux[2][2][0]$678 $mux
  let w147 := Word.mux (Word.bit w134 0) [(Word.bit w143 0), (Word.bit w143 1), (Word.bit w143 2), (Word.bit w143 3), (Word.bit w143 4), (Word.bit w143 5), (Word.bit w143 6), (Word.bit w143 7), (Word.bit w143 8)] [(Word.bit w94 0), (Word.bit w94 1), (Word.bit w94 2), (Word.bit w94 3), (Word.bit w94 4), (Word.bit w94 5), (Word.bit w94 6), (Word.bit w94 7), (Word.bit w94 8)]
  -- $memory\mem$wrmux[3][2][0]$696 $mux
  let w148 := Word.mux (Word.bit w136 0) [(Word.bit w144 0), (Word.bit w144 1), (Word.bit w144 2), (Word.bit w144 3), (Word.bit w144 4), (Word.bit w144 5), (Word.bit w144 6), (Word.bit w144 7), (Word.bit w144 8)] [(Word.bit w94 0), (Word.bit w94 1), (Word.bit w94 2), (Word.bit w94 3), (Word.bit w94 4), (Word.bit w94 5), (Word.bit w94 6), (Word.bit w94 7), (Word.bit w94 8)]
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 8⟩, ⟨"s_axis_tkeep", 1⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩, ⟨"pause_req", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩, ⟨"pause_ack", 1⟩, ⟨"status_depth", 3⟩, ⟨"status_depth_commit", 3⟩, ⟨"status_overflow", 1⟩, ⟨"status_bad_frame", 1⟩, ⟨"status_good_frame", 1⟩]
    initial := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    data := [(Word.bit w31 0), (.reg 50), (.reg 51), (.reg 52), (.reg 53), (.reg 54), (.reg 55), (.reg 56), (.reg 57), (.constant true), (.reg 40), (.reg 58), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.reg 59), (.reg 60), (.reg 61), (.reg 62), (.reg 63), (.reg 64), (.reg 74), (.constant false), (.constant false)]
    next := [(Word.bit w145 0), (Word.bit w145 1), (Word.bit w145 2), (Word.bit w145 3), (Word.bit w145 4), (Word.bit w145 5), (Word.bit w145 6), (Word.bit w145 7), (Word.bit w145 8), (Word.bit w146 0), (Word.bit w146 1), (Word.bit w146 2), (Word.bit w146 3), (Word.bit w146 4), (Word.bit w146 5), (Word.bit w146 6), (Word.bit w146 7), (Word.bit w146 8), (Word.bit w147 0), (Word.bit w147 1), (Word.bit w147 2), (Word.bit w147 3), (Word.bit w147 4), (Word.bit w147 5), (Word.bit w147 6), (Word.bit w147 7), (Word.bit w147 8), (Word.bit w148 0), (Word.bit w148 1), (Word.bit w148 2), (Word.bit w148 3), (Word.bit w148 4), (Word.bit w148 5), (Word.bit w148 6), (Word.bit w148 7), (Word.bit w148 8), (Word.bit w37 0), (Word.bit w37 1), (Word.bit w37 2), (Word.bit w40 0), (Word.bit w35 0), (Word.bit w28 0), (Word.bit w28 1), (Word.bit w28 2), (Word.bit w28 3), (Word.bit w28 4), (Word.bit w28 5), (Word.bit w28 6), (Word.bit w28 7), (Word.bit w28 8), (Word.bit w29 0), (Word.bit w29 1), (Word.bit w29 2), (Word.bit w29 3), (Word.bit w29 4), (Word.bit w29 5), (Word.bit w29 6), (Word.bit w29 7), (Word.bit w29 8), (Word.bit w7 0), (Word.bit w7 1), (Word.bit w7 2), (Word.bit w8 0), (Word.bit w8 1), (Word.bit w8 2), (Word.bit w116 0), (Word.bit w116 1), (Word.bit w116 2), (Word.bit w115 0), (Word.bit w115 1), (Word.bit w115 2), (Word.bit w99 0), (Word.bit w98 0), (Word.bit w114 0), (Word.bit w96 0)] }

end StreamLib.Netlist
