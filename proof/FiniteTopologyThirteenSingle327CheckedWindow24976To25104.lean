module

public import FiniteTopologyThirteenSingle327Gate24976To25104
public import FiniteTopologyThirteenSingle327Residual1729To1732Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_24976_25104 : ((third.drop 6976).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_24976_25104]
  have row1729 : indexedFinalGate [3192, 4008, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1729
  have row1730 : indexedFinalGate [3704, 4008, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1730
  have row1731 : indexedFinalGate [3704, 4008, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1731
  simp only [residualRowsWindow24976, List.all_cons, List.all_nil, Bool.true_and, row1729, row1730, row1731]

#print axioms checked_window_24976_25104

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
