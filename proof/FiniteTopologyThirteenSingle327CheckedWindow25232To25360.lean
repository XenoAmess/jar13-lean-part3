module

public import FiniteTopologyThirteenSingle327Gate25232To25360
public import FiniteTopologyThirteenSingle327Residual1752To1757Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_25232_25360 : ((third.drop 7232).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_25232_25360]
  have row1752 : indexedFinalGate [3192, 3976, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1752
  have row1753 : indexedFinalGate [3128, 4040, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1753
  have row1754 : indexedFinalGate [3640, 4040, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1754
  have row1755 : indexedFinalGate [3640, 4040, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1755
  have row1756 : indexedFinalGate [3640, 4040, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1756
  simp only [residualRowsWindow25232, List.all_cons, List.all_nil, Bool.true_and, row1752, row1753, row1754, row1755, row1756]

#print axioms checked_window_25232_25360

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
