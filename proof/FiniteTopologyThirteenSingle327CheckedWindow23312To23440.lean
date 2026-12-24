module

public import FiniteTopologyThirteenSingle327Gate23312To23440
public import FiniteTopologyThirteenSingle327Residual1611To1619Checked
public import FiniteTopologyThirteenSingle327Residual1619To1623Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_23312_23440 : ((third.drop 5312).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_23312_23440]
  have row1611 : indexedFinalGate [3312, 3864, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1611
  have row1612 : indexedFinalGate [3184, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1612
  have row1613 : indexedFinalGate [3696, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1613
  have row1614 : indexedFinalGate [3696, 3992, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1614
  have row1615 : indexedFinalGate [3952, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1615
  have row1616 : indexedFinalGate [3952, 3992, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1616
  have row1617 : indexedFinalGate [3952, 3992, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1617
  have row1618 : indexedFinalGate [3952, 3992, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1618
  have row1619 : indexedFinalGate [3952, 3992, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1619
  have row1620 : indexedFinalGate [3952, 3992, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1620
  have row1621 : indexedFinalGate [3120, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1621
  have row1622 : indexedFinalGate [3632, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1622
  simp only [residualRowsWindow23312, List.all_cons, List.all_nil, Bool.true_and, row1611, row1612, row1613, row1614, row1615, row1616, row1617, row1618, row1619, row1620, row1621, row1622]

#print axioms checked_window_23312_23440

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
