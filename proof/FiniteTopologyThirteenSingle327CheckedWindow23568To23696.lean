module

public import FiniteTopologyThirteenSingle327Gate23568To23696
public import FiniteTopologyThirteenSingle327Residual1672To1680Checked
public import FiniteTopologyThirteenSingle327Residual1680To1688Checked
public import FiniteTopologyThirteenSingle327Residual1688To1696Checked
public import FiniteTopologyThirteenSingle327Residual1696To1704Checked
public import FiniteTopologyThirteenSingle327Residual1704To1706Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_23568_23696 : ((third.drop 5568).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_23568_23696]
  have row1672 : indexedFinalGate [4048, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1672
  have row1673 : indexedFinalGate [4048, 4088, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1673
  have row1674 : indexedFinalGate [4048, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1674
  have row1675 : indexedFinalGate [4048, 4088, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1675
  have row1676 : indexedFinalGate [4048, 4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1676
  have row1677 : indexedFinalGate [4048, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1677
  have row1678 : indexedFinalGate [4048, 4088, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1678
  have row1679 : indexedFinalGate [4048, 4088, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1679
  have row1680 : indexedFinalGate [4048, 4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1680
  have row1681 : indexedFinalGate [4048, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1681
  have row1682 : indexedFinalGate [4048, 4088, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1682
  have row1683 : indexedFinalGate [4048, 4088, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1683
  have row1684 : indexedFinalGate [4048, 4088, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1684
  have row1685 : indexedFinalGate [4048, 4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1685
  have row1686 : indexedFinalGate [4080, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1686
  have row1687 : indexedFinalGate [4080, 4088, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1687
  have row1688 : indexedFinalGate [4080, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1688
  have row1689 : indexedFinalGate [4080, 4088, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1689
  have row1690 : indexedFinalGate [4080, 4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1690
  have row1691 : indexedFinalGate [4080, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1691
  have row1692 : indexedFinalGate [4080, 4088, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1692
  have row1693 : indexedFinalGate [4080, 4088, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1693
  have row1694 : indexedFinalGate [4080, 4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1694
  have row1695 : indexedFinalGate [4080, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1695
  have row1696 : indexedFinalGate [4080, 4088, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1696
  have row1697 : indexedFinalGate [4080, 4088, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1697
  have row1698 : indexedFinalGate [4080, 4088, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1698
  have row1699 : indexedFinalGate [4080, 4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1699
  have row1700 : indexedFinalGate [4080, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1700
  have row1701 : indexedFinalGate [4080, 4088, 4088, 4064, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1701
  have row1702 : indexedFinalGate [4080, 4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1702
  have row1703 : indexedFinalGate [4080, 4088, 4088, 4064, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1703
  have row1704 : indexedFinalGate [4080, 4088, 4088, 4064, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1704
  have row1705 : indexedFinalGate [4080, 4088, 4088, 4064, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1705
  simp only [residualRowsWindow23568, List.all_cons, List.all_nil, Bool.true_and, row1672, row1673, row1674, row1675, row1676, row1677, row1678, row1679, row1680, row1681, row1682, row1683, row1684, row1685, row1686, row1687, row1688, row1689, row1690, row1691, row1692, row1693, row1694, row1695, row1696, row1697, row1698, row1699, row1700, row1701, row1702, row1703, row1704, row1705]

#print axioms checked_window_23568_23696

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
