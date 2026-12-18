import StreamLib.Netlist.Basic

namespace StreamLib.Netlist

def simple : Circuit :=
  -- input rst: 0..0
  -- input s_axis_tdata: 1..8
  -- input s_axis_tkeep: 9..9
  -- input s_axis_tvalid: 10..10
  -- input s_axis_tlast: 11..11
  -- input s_axis_tid: 12..19
  -- input s_axis_tdest: 20..27
  -- input s_axis_tuser: 28..28
  -- input m_axis_tready: 29..29
  -- registers $procdff$65: 0..0; Q=[14]
  -- registers $procdff$66: 1..8; Q=[33, 34, 35, 36, 37, 38, 39, 40]
  -- registers $procdff$68: 9..9; Q=[41]
  -- registers $procdff$69: 10..10; Q=[43]
  -- $procmux$54 $mux
  let w0 := Word.mux (.input 29) [(.reg 9)] [(.constant false)]
  -- $procmux$60 $mux
  let w1 := Word.mux (.reg 0) [(.constant false)] [(.constant true)]
  -- $procmux$47 $mux
  let w2 := Word.mux (Word.bit w1 0) [(.reg 10)] [(.input 11)]
  -- $procmux$51 $mux
  let w3 := Word.mux (Word.bit w1 0) [(.reg 1), (.reg 2), (.reg 3), (.reg 4), (.reg 5), (.reg 6), (.reg 7), (.reg 8)] [(.input 1), (.input 2), (.input 3), (.input 4), (.input 5), (.input 6), (.input 7), (.input 8)]
  -- $procmux$63 $mux
  let w4 := Word.mux (.reg 0) [(Word.bit w0 0)] [(.input 10)]
  -- $/mnt/c/dev/scratch/rtl/verilog-axis/rtl/axis_register.v:227$logic_not$26 $logic_not
  let w5 := [.inv (Word.nonzero [(Word.bit w4 0)])]
  -- $procmux$37 $mux
  let w6 := Word.mux (.input 0) [(Word.bit w4 0)] [(.constant false)]
  -- $procmux$39 $mux
  let w7 := Word.mux (.input 0) [(Word.bit w5 0)] [(.constant false)]
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 8⟩, ⟨"s_axis_tkeep", 1⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩]
    initial := [false, false, false, false, false, false, false, false, false, false, false]
    data := [(.reg 0), (.reg 1), (.reg 2), (.reg 3), (.reg 4), (.reg 5), (.reg 6), (.reg 7), (.reg 8), (.constant true), (.reg 9), (.reg 10), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false), (.constant false)]
    next := [(Word.bit w7 0), (Word.bit w3 0), (Word.bit w3 1), (Word.bit w3 2), (Word.bit w3 3), (Word.bit w3 4), (Word.bit w3 5), (Word.bit w3 6), (Word.bit w3 7), (Word.bit w6 0), (Word.bit w2 0)] }

end StreamLib.Netlist
