module

public import FiniteTopologyThirteenSingle327Gate23056To23184
public import FiniteTopologyThirteenSingle327Residual1590To1596Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_23056_23184 : ((third.drop 5056).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_23056_23184]
  have row1590 : indexedFinalGate [3824, 3896, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1590
  have row1591 : indexedFinalGate [3824, 3896, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1591
  have row1592 : indexedFinalGate [3184, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1592
  have row1593 : indexedFinalGate [3696, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1593
  have row1594 : indexedFinalGate [3696, 4024, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1594
  have row1595 : indexedFinalGate [3952, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1595
  simp only [residualRowsWindow23056, List.all_cons, List.all_nil, Bool.true_and, row1590, row1591, row1592, row1593, row1594, row1595]

#print axioms checked_window_23056_23184

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
