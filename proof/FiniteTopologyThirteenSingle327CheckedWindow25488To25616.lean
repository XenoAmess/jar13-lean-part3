module

public import FiniteTopologyThirteenSingle327Gate25488To25616
public import FiniteTopologyThirteenSingle327Residual1786To1794Checked
public import FiniteTopologyThirteenSingle327Residual1794To1798Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_25488_25616 : ((third.drop 7488).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_25488_25616]
  have row1786 : indexedFinalGate [4056, 4072, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1786
  have row1787 : indexedFinalGate [4056, 4072, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1787
  have row1788 : indexedFinalGate [4056, 4072, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1788
  have row1789 : indexedFinalGate [4056, 4072, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1789
  have row1790 : indexedFinalGate [4056, 4072, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1790
  have row1791 : indexedFinalGate [4056, 4072, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1791
  have row1792 : indexedFinalGate [4056, 4072, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1792
  have row1793 : indexedFinalGate [4056, 4072, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1793
  have row1794 : indexedFinalGate [4056, 4072, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1794
  have row1795 : indexedFinalGate [4056, 4072, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1795
  have row1796 : indexedFinalGate [4056, 4072, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1796
  have row1797 : indexedFinalGate [4056, 4072, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1797
  simp only [residualRowsWindow25488, List.all_cons, List.all_nil, Bool.true_and, row1786, row1787, row1788, row1789, row1790, row1791, row1792, row1793, row1794, row1795, row1796, row1797]

#print axioms checked_window_25488_25616

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
