module

public import FiniteTopologyThirteenSingle327Gate26384To26512
public import FiniteTopologyThirteenSingle327Residual1914To1921Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_26384_26512 : ((third.drop 8384).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_26384_26512]
  have row1914 : indexedFinalGate [3320, 3896, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1914
  have row1915 : indexedFinalGate [3192, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1915
  have row1916 : indexedFinalGate [3704, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1916
  have row1917 : indexedFinalGate [3704, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1917
  have row1918 : indexedFinalGate [3960, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1918
  have row1919 : indexedFinalGate [3960, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1919
  have row1920 : indexedFinalGate [3960, 4024, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1920
  simp only [residualRowsWindow26384, List.all_cons, List.all_nil, Bool.true_and, row1914, row1915, row1916, row1917, row1918, row1919, row1920]

#print axioms checked_window_26384_26512

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
