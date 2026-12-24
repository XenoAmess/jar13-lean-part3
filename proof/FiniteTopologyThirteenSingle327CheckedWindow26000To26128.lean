module

public import FiniteTopologyThirteenSingle327Gate26000To26128
public import FiniteTopologyThirteenSingle327Residual1819To1827Checked
public import FiniteTopologyThirteenSingle327Residual1827To1829Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_26000_26128 : ((third.drop 8000).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_26000_26128]
  have row1819 : indexedFinalGate [3304, 3864, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1819
  have row1820 : indexedFinalGate [3176, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1820
  have row1821 : indexedFinalGate [3688, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1821
  have row1822 : indexedFinalGate [3688, 3992, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1822
  have row1823 : indexedFinalGate [3944, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1823
  have row1824 : indexedFinalGate [3944, 3992, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1824
  have row1825 : indexedFinalGate [3944, 3992, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1825
  have row1826 : indexedFinalGate [3944, 3992, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1826
  have row1827 : indexedFinalGate [3944, 3992, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1827
  have row1828 : indexedFinalGate [3944, 3992, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1828
  simp only [residualRowsWindow26000, List.all_cons, List.all_nil, Bool.true_and, row1819, row1820, row1821, row1822, row1823, row1824, row1825, row1826, row1827, row1828]

#print axioms checked_window_26000_26128

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
