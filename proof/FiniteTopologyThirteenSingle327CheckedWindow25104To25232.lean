module

public import FiniteTopologyThirteenSingle327Gate25104To25232
public import FiniteTopologyThirteenSingle327Residual1732To1740Checked
public import FiniteTopologyThirteenSingle327Residual1740To1748Checked
public import FiniteTopologyThirteenSingle327Residual1748To1752Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_25104_25232 : ((third.drop 7104).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_25104_25232]
  have row1732 : indexedFinalGate [3128, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1732
  have row1733 : indexedFinalGate [3640, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1733
  have row1734 : indexedFinalGate [3640, 4072, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1734
  have row1735 : indexedFinalGate [3640, 4072, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1735
  have row1736 : indexedFinalGate [3896, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1736
  have row1737 : indexedFinalGate [3896, 4072, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1737
  have row1738 : indexedFinalGate [3896, 4072, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1738
  have row1739 : indexedFinalGate [3896, 4072, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1739
  have row1740 : indexedFinalGate [3896, 4072, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1740
  have row1741 : indexedFinalGate [3896, 4072, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1741
  have row1742 : indexedFinalGate [4024, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1742
  have row1743 : indexedFinalGate [4024, 4072, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1743
  have row1744 : indexedFinalGate [4024, 4072, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1744
  have row1745 : indexedFinalGate [4024, 4072, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1745
  have row1746 : indexedFinalGate [4024, 4072, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1746
  have row1747 : indexedFinalGate [4024, 4072, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1747
  have row1748 : indexedFinalGate [4024, 4072, 4056, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1748
  have row1749 : indexedFinalGate [4024, 4072, 4056, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1749
  have row1750 : indexedFinalGate [4024, 4072, 4056, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1750
  have row1751 : indexedFinalGate [4024, 4072, 4056, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1751
  simp only [residualRowsWindow25104, List.all_cons, List.all_nil, Bool.true_and, row1732, row1733, row1734, row1735, row1736, row1737, row1738, row1739, row1740, row1741, row1742, row1743, row1744, row1745, row1746, row1747, row1748, row1749, row1750, row1751]

#print axioms checked_window_25104_25232

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
