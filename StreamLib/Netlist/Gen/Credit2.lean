import StreamLib.Netlist.Graph

namespace StreamLib.Netlist.Gen

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def Credit2Cells0 : Array Cell := #[
  ⟨.reduceOr, #[5, 6], #[], #[], 1, false, false⟩,
  ⟨.mux, #[0], #[1], #[4], 1, false, false⟩,
  ⟨.and, #[3], #[7], #[], 1, false, false⟩,
  ⟨.sub, #[5, 6], #[9], #[], 2, false, false⟩,
  ⟨.add, #[10, 11], #[8], #[], 2, false, false⟩,
  ⟨.mux, #[12, 13], #[0, 1], #[2], 2, false, false⟩
]

def Credit2 : Graph :=
  { inputs := [⟨"reset_i", 1⟩, ⟨"v_i", 1⟩, ⟨"credit_i", 1⟩]
    outputs := [⟨"ready_and_o", 1⟩, ⟨"v_o", 1⟩]
    initial := #[false, false]
    cells := Credit2Cells0
    data := #[7, 9]
    next := #[14, 15] }

end StreamLib.Netlist.Gen
