import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def Credit4Cells0 : Array Cell := #[
  ⟨.reduceOr, #[5, 6, 7], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[4], 1, false, false⟩,
  ⟨.and, #[3], #[8], #[], 1, false, false⟩,
  ⟨.sub, #[5, 6, 7], #[10], #[], 3, false, false⟩,
  ⟨.add, #[11, 12, 13], #[9], #[], 3, false, false⟩,
  ⟨.mux, #[14, 15, 16], #[0, 0, 1], #[2], 3, false, false⟩
]

def Credit4 : Graph :=
  { inputs := [⟨"reset_i", 1⟩, ⟨"v_i", 1⟩, ⟨"credit_i", 1⟩]
    outputs := [⟨"ready_and_o", 1⟩, ⟨"v_o", 1⟩]
    initial := #[false, false, false]
    cells := Credit4Cells0
    data := #[8, 10]
    next := #[17, 18, 19] }

end StreamLib.Netlist.Gen
