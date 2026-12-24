module

public import FiniteTopologyThirteenSingle327Gate23184To23312
public import FiniteTopologyThirteenSingle327Residual1596To1604Checked
public import FiniteTopologyThirteenSingle327Residual1604To1611Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_23184_23312 : ((third.drop 5184).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_23184_23312]
  have row1596 : indexedFinalGate [3952, 4024, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1596
  have row1597 : indexedFinalGate [3952, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1597
  have row1598 : indexedFinalGate [3952, 4024, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1598
  have row1599 : indexedFinalGate [3952, 4024, 4056, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1599
  have row1600 : indexedFinalGate [3952, 4024, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1600
  have row1601 : indexedFinalGate [4080, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1601
  have row1602 : indexedFinalGate [4080, 4024, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1602
  have row1603 : indexedFinalGate [4080, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1603
  have row1604 : indexedFinalGate [4080, 4024, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1604
  have row1605 : indexedFinalGate [4080, 4024, 4056, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1605
  have row1606 : indexedFinalGate [4080, 4024, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1606
  have row1607 : indexedFinalGate [4080, 4024, 4056, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1607
  have row1608 : indexedFinalGate [4080, 4024, 4056, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1608
  have row1609 : indexedFinalGate [4080, 4024, 4056, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1609
  have row1610 : indexedFinalGate [4080, 4024, 4056, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1610
  simp only [residualRowsWindow23184, List.all_cons, List.all_nil, Bool.true_and, row1596, row1597, row1598, row1599, row1600, row1601, row1602, row1603, row1604, row1605, row1606, row1607, row1608, row1609, row1610]

#print axioms checked_window_23184_23312

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
