import StreamLib.Netlist.Basic

namespace StreamLib.Netlist

def skid : Circuit :=
  -- input rst: 0..0
  -- input s_axis_tdata: 1..8
  -- input s_axis_tkeep: 9..9
  -- input s_axis_tvalid: 10..10
  -- input s_axis_tlast: 11..11
  -- input s_axis_tid: 12..19
  -- input s_axis_tdest: 20..27
  -- input s_axis_tuser: 28..28
  -- input m_axis_tready: 29..29
  -- registers $procdff$156: 0..0; Q=[14]
  -- registers $procdff$157: 1..8; Q=[33, 34, 35, 36, 37, 38, 39, 40]
  -- registers $procdff$159: 9..9; Q=[41]
  -- registers $procdff$160: 10..10; Q=[43]
  -- registers $procdff$164: 11..18; Q=[71, 72, 73, 74, 75, 76, 77, 78]
  -- registers $procdff$166: 19..19; Q=[47]
  -- registers $procdff$167: 20..20; Q=[81]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_register.v:131$logic_not$26 $logic_not
  let w0 := [.inv (Word.nonzero [(.reg 19)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_register.v:131$logic_not$28 $logic_not
  let w1 := [.inv (Word.nonzero [(.input 10)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_register.v:144$logic_not$33 $logic_not
  let w2 := [.inv (Word.nonzero [(.reg 9)])]
  -- $procmux$100 $mux
  let w3 := Word.mux (.input 29) [(.constant false)] [(.constant true)]
  -- $procmux$106 $mux
  let w4 := Word.mux (.input 29) [(.reg 19)] [(.constant false)]
  -- $procmux$112 $mux
  let w5 := Word.mux (.input 29) [(.reg 9)] [(.reg 19)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_register.v:131$logic_or$29 $logic_or
  let w6 := [.or (Word.nonzero [(Word.bit w2 0)]) (Word.nonzero [(Word.bit w1 0)])]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_register.v:144$logic_or$34 $logic_or
  let w7 := [.or (Word.nonzero [(.input 29)]) (Word.nonzero [(Word.bit w2 0)])]
  -- $procmux$154 $mux
  let w8 := Word.mux (.reg 0) [(Word.bit w3 0)] [(.constant false)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_register.v:131$logic_and$30 $logic_and
  let w9 := [.and (Word.nonzero [(Word.bit w0 0)]) (Word.nonzero [(Word.bit w6 0)])]
  -- $procmux$119 $mux
  let w10 := Word.mux (Word.bit w7 0) [(.constant false)] [(.constant true)]
  -- $procmux$125 $mux
  let w11 := Word.mux (Word.bit w7 0) [(.reg 9)] [(.input 10)]
  -- $procmux$131 $mux
  let w12 := Word.mux (Word.bit w7 0) [(.constant true)] [(.constant false)]
  -- $procmux$137 $mux
  let w13 := Word.mux (Word.bit w7 0) [(.input 10)] [(.reg 19)]
  -- $procmux$84 $mux
  let w14 := Word.mux (Word.bit w8 0) [(.reg 10)] [(.reg 20)]
  -- $procmux$94 $mux
  let w15 := Word.mux (Word.bit w8 0) [(.reg 1), (.reg 2), (.reg 3), (.reg 4), (.reg 5), (.reg 6), (.reg 7), (.reg 8)] [(.reg 11), (.reg 12), (.reg 13), (.reg 14), (.reg 15), (.reg 16), (.reg 17), (.reg 18)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_register.v:131$logic_or$31 $logic_or
  let w16 := [.or (Word.nonzero [(.input 29)]) (Word.nonzero [(Word.bit w9 0)])]
  -- $procmux$142 $mux
  let w17 := Word.mux (.reg 0) [(.constant false)] [(Word.bit w12 0)]
  -- $procmux$145 $mux
  let w18 := Word.mux (.reg 0) [(.constant false)] [(Word.bit w10 0)]
  -- $procmux$148 $mux
  let w19 := Word.mux (.reg 0) [(Word.bit w4 0)] [(Word.bit w13 0)]
  -- $procmux$151 $mux
  let w20 := Word.mux (.reg 0) [(Word.bit w5 0)] [(Word.bit w11 0)]
  -- $procmux$51 $mux
  let w21 := Word.mux (.input 0) [(Word.bit w19 0)] [(.constant false)]
  -- $procmux$53 $mux
  let w22 := Word.mux (.input 0) [(Word.bit w20 0)] [(.constant false)]
  -- $procmux$55 $mux
  let w23 := Word.mux (.input 0) [(Word.bit w16 0)] [(.constant false)]
  -- $procmux$63 $mux
  let w24 := Word.mux (Word.bit w17 0) [(.reg 20)] [(.input 11)]
  -- $procmux$67 $mux
  let w25 := Word.mux (Word.bit w17 0) [(.reg 11), (.reg 12), (.reg 13), (.reg 14), (.reg 15), (.reg 16), (.reg 17), (.reg 18)] [(.input 1), (.input 2), (.input 3), (.input 4), (.input 5), (.input 6), (.input 7), (.input 8)]
  -- $procmux$87 $mux
  let w26 := Word.mux (Word.bit w18 0) [(Word.bit w14 0)] [(.input 11)]
  -- $procmux$97 $mux
  let w27 := Word.mux (Word.bit w18 0) [(Word.bit w15 0), (Word.bit w15 1), (Word.bit w15 2), (Word.bit w15 3), (Word.bit w15 4), (Word.bit w15 5), (Word.bit w15 6), (Word.bit w15 7)] [(.input 1), (.input 2), (.input 3), (.input 4), (.input 5), (.input 6), (.input 7), (.input 8)]
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 8⟩, ⟨"s_axis_tkeep", 1⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩]
    initial := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    data := [(.reg 0), (.reg 1), (.reg 2), (.reg 3), (.reg 4), (.reg 5), (.reg 6), (.reg 7), (.reg 8), (.constant true), (.reg 9), (.reg 10), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)]
    next := [(Word.bit w23 0), (Word.bit w27 0), (Word.bit w27 1), (Word.bit w27 2), (Word.bit w27 3), (Word.bit w27 4), (Word.bit w27 5), (Word.bit w27 6), (Word.bit w27 7), (Word.bit w22 0), (Word.bit w26 0), (Word.bit w25 0), (Word.bit w25 1), (Word.bit w25 2), (Word.bit w25 3), (Word.bit w25 4), (Word.bit w25 5), (Word.bit w25 6), (Word.bit w25 7), (Word.bit w21 0), (Word.bit w24 0)] }

end StreamLib.Netlist
