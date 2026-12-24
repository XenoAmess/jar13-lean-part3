module

public import FiniteTopologyThirteenSingle327Gate25360To25488
public import FiniteTopologyThirteenSingle327Residual1757To1765Checked
public import FiniteTopologyThirteenSingle327Residual1765To1773Checked
public import FiniteTopologyThirteenSingle327Residual1773To1781Checked
public import FiniteTopologyThirteenSingle327Residual1781To1786Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_25360_25488 : ((third.drop 7360).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_25360_25488]
  have row1757 : indexedFinalGate [3896, 4040, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1757
  have row1758 : indexedFinalGate [3896, 4040, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1758
  have row1759 : indexedFinalGate [3896, 4040, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1759
  have row1760 : indexedFinalGate [3896, 4040, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1760
  have row1761 : indexedFinalGate [3896, 4040, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1761
  have row1762 : indexedFinalGate [3896, 4040, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1762
  have row1763 : indexedFinalGate [3096, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1763
  have row1764 : indexedFinalGate [3608, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1764
  have row1765 : indexedFinalGate [3608, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1765
  have row1766 : indexedFinalGate [3608, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1766
  have row1767 : indexedFinalGate [3864, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1767
  have row1768 : indexedFinalGate [3864, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1768
  have row1769 : indexedFinalGate [3864, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1769
  have row1770 : indexedFinalGate [3864, 4072, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1770
  have row1771 : indexedFinalGate [3864, 4072, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1771
  have row1772 : indexedFinalGate [3864, 4072, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1772
  have row1773 : indexedFinalGate [3992, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1773
  have row1774 : indexedFinalGate [3992, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1774
  have row1775 : indexedFinalGate [3992, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1775
  have row1776 : indexedFinalGate [3992, 4072, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1776
  have row1777 : indexedFinalGate [3992, 4072, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1777
  have row1778 : indexedFinalGate [3992, 4072, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1778
  have row1779 : indexedFinalGate [3992, 4072, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1779
  have row1780 : indexedFinalGate [3992, 4072, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1780
  have row1781 : indexedFinalGate [3992, 4072, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1781
  have row1782 : indexedFinalGate [3992, 4072, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1782
  have row1783 : indexedFinalGate [4056, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1783
  have row1784 : indexedFinalGate [4056, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1784
  have row1785 : indexedFinalGate [4056, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1785
  simp only [residualRowsWindow25360, List.all_cons, List.all_nil, Bool.true_and, row1757, row1758, row1759, row1760, row1761, row1762, row1763, row1764, row1765, row1766, row1767, row1768, row1769, row1770, row1771, row1772, row1773, row1774, row1775, row1776, row1777, row1778, row1779, row1780, row1781, row1782, row1783, row1784, row1785]

#print axioms checked_window_25360_25488

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
