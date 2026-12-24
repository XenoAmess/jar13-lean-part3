module

public import FiniteTopologyThirteenSingle327Gate24592To24720
public import FiniteTopologyThirteenSingle327Residual1722To1729Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_24592_24720 : ((third.drop 6592).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_24592_24720]
  have row1722 : indexedFinalGate [4024, 4056, 4072, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1722
  have row1723 : indexedFinalGate [4024, 4056, 4072, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1723
  have row1724 : indexedFinalGate [4024, 4056, 4072, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1724
  have row1725 : indexedFinalGate [4024, 4056, 4072, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1725
  have row1726 : indexedFinalGate [4024, 4056, 4072, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1726
  have row1727 : indexedFinalGate [4024, 4056, 4072, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1727
  have row1728 : indexedFinalGate [4024, 4056, 4072, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1728
  simp only [residualRowsWindow24592, List.all_cons, List.all_nil, Bool.true_and, row1722, row1723, row1724, row1725, row1726, row1727, row1728]

#print axioms checked_window_24592_24720

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
