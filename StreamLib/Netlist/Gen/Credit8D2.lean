import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def Credit8D2Cells0 : Array Cell := #[
  ⟨.reduceOr, #[5, 6, 7, 8], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0, 0], #[0, 1], #[4], 2, false, false⟩,
  ⟨.and, #[3], #[9], #[], 1, false, false⟩,
  ⟨.sub, #[5, 6, 7, 8], #[12, 0], #[], 4, false, false⟩,
  ⟨.add, #[13, 14, 15, 16], #[10, 11], #[], 4, false, false⟩,
  ⟨.mux, #[17, 18, 19, 20], #[0, 0, 1, 0], #[2], 4, false, false⟩
]

def Credit8D2 : Graph :=
  { inputs := [⟨"reset_i", 1⟩, ⟨"v_i", 1⟩, ⟨"credit_i", 1⟩]
    outputs := [⟨"ready_and_o", 1⟩, ⟨"v_o", 1⟩]
    initial := #[false, false, false, false]
    cells := Credit8D2Cells0
    data := #[9, 12]
    next := #[21, 22, 23, 24] }

end StreamLib.Netlist.Gen
