module

public import FiniteTopologyThirteenSingle327Gate25744To25872
public import FiniteTopologyThirteenSingle327Residual1798To1800Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_25744_25872 : ((third.drop 7744).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_25744_25872]
  have row1798 : indexedFinalGate [3816, 3896, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1798
  have row1799 : indexedFinalGate [3816, 3896, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1799
  simp only [residualRowsWindow25744, List.all_cons, List.all_nil, Bool.true_and, row1798, row1799]

#print axioms checked_window_25744_25872

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
