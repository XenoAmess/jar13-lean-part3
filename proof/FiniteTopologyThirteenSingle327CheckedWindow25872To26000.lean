module

public import FiniteTopologyThirteenSingle327Gate25872To26000
public import FiniteTopologyThirteenSingle327Residual1800To1808Checked
public import FiniteTopologyThirteenSingle327Residual1808To1816Checked
public import FiniteTopologyThirteenSingle327Residual1816To1819Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_25872_26000 : ((third.drop 7872).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_25872_26000]
  have row1800 : indexedFinalGate [3176, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1800
  have row1801 : indexedFinalGate [3688, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1801
  have row1802 : indexedFinalGate [3688, 4024, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1802
  have row1803 : indexedFinalGate [3944, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1803
  have row1804 : indexedFinalGate [3944, 4024, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1804
  have row1805 : indexedFinalGate [3944, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1805
  have row1806 : indexedFinalGate [3944, 4024, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1806
  have row1807 : indexedFinalGate [3944, 4024, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1807
  have row1808 : indexedFinalGate [3944, 4024, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1808
  have row1809 : indexedFinalGate [4072, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1809
  have row1810 : indexedFinalGate [4072, 4024, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1810
  have row1811 : indexedFinalGate [4072, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1811
  have row1812 : indexedFinalGate [4072, 4024, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1812
  have row1813 : indexedFinalGate [4072, 4024, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1813
  have row1814 : indexedFinalGate [4072, 4024, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1814
  have row1815 : indexedFinalGate [4072, 4024, 4056, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1815
  have row1816 : indexedFinalGate [4072, 4024, 4056, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1816
  have row1817 : indexedFinalGate [4072, 4024, 4056, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1817
  have row1818 : indexedFinalGate [4072, 4024, 4056, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1818
  simp only [residualRowsWindow25872, List.all_cons, List.all_nil, Bool.true_and, row1800, row1801, row1802, row1803, row1804, row1805, row1806, row1807, row1808, row1809, row1810, row1811, row1812, row1813, row1814, row1815, row1816, row1817, row1818]

#print axioms checked_window_25872_26000

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
