import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def AdapterBypass : Graph :=
  { inputs := [⟨"rst", 1⟩, ⟨"s_axis_tdata", 8⟩, ⟨"s_axis_tkeep", 1⟩, ⟨"s_axis_tvalid", 1⟩, ⟨"s_axis_tlast", 1⟩, ⟨"s_axis_tid", 8⟩, ⟨"s_axis_tdest", 8⟩, ⟨"s_axis_tuser", 1⟩, ⟨"m_axis_tready", 1⟩]
    outputs := [⟨"s_axis_tready", 1⟩, ⟨"m_axis_tdata", 8⟩, ⟨"m_axis_tkeep", 1⟩, ⟨"m_axis_tvalid", 1⟩, ⟨"m_axis_tlast", 1⟩, ⟨"m_axis_tid", 8⟩, ⟨"m_axis_tdest", 8⟩, ⟨"m_axis_tuser", 1⟩]
    initial := #[]
    cells := #[]
    data := #[31, 3, 4, 5, 6, 7, 8, 9, 10, 1, 12, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    next := #[] }

end StreamLib.Netlist.Gen
