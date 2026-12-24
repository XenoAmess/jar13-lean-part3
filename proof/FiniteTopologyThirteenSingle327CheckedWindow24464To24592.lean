module

public import FiniteTopologyThirteenSingle327Gate24464To24592
public import FiniteTopologyThirteenSingle327Residual1706To1714Checked
public import FiniteTopologyThirteenSingle327Residual1714To1722Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_24464_24592 : ((third.drop 6464).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_24464_24592]
  have row1706 : indexedFinalGate [3192, 3992, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1706
  have row1707 : indexedFinalGate [3704, 3992, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1707
  have row1708 : indexedFinalGate [3704, 3992, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1708
  have row1709 : indexedFinalGate [3128, 4056, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1709
  have row1710 : indexedFinalGate [3640, 4056, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1710
  have row1711 : indexedFinalGate [3640, 4056, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1711
  have row1712 : indexedFinalGate [3640, 4056, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1712
  have row1713 : indexedFinalGate [3896, 4056, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1713
  have row1714 : indexedFinalGate [3896, 4056, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1714
  have row1715 : indexedFinalGate [3896, 4056, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1715
  have row1716 : indexedFinalGate [3896, 4056, 4072, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1716
  have row1717 : indexedFinalGate [3896, 4056, 4072, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1717
  have row1718 : indexedFinalGate [3896, 4056, 4072, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1718
  have row1719 : indexedFinalGate [4024, 4056, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1719
  have row1720 : indexedFinalGate [4024, 4056, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1720
  have row1721 : indexedFinalGate [4024, 4056, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1721
  simp only [residualRowsWindow24464, List.all_cons, List.all_nil, Bool.true_and, row1706, row1707, row1708, row1709, row1710, row1711, row1712, row1713, row1714, row1715, row1716, row1717, row1718, row1719, row1720, row1721]

#print axioms checked_window_24464_24592

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
