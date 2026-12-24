module

public import FiniteTopologyThirteenSingle327Gate23440To23568
public import FiniteTopologyThirteenSingle327Residual1623To1631Checked
public import FiniteTopologyThirteenSingle327Residual1631To1639Checked
public import FiniteTopologyThirteenSingle327Residual1639To1647Checked
public import FiniteTopologyThirteenSingle327Residual1647To1655Checked
public import FiniteTopologyThirteenSingle327Residual1655To1663Checked
public import FiniteTopologyThirteenSingle327Residual1663To1671Checked
public import FiniteTopologyThirteenSingle327Residual1671To1672Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_23440_23568 : ((third.drop 5440).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_23440_23568]
  have row1623 : indexedFinalGate [3632, 4056, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1623
  have row1624 : indexedFinalGate [3632, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1624
  have row1625 : indexedFinalGate [3888, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1625
  have row1626 : indexedFinalGate [3888, 4056, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1626
  have row1627 : indexedFinalGate [3888, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1627
  have row1628 : indexedFinalGate [3888, 4056, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1628
  have row1629 : indexedFinalGate [3888, 4056, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1629
  have row1630 : indexedFinalGate [3888, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1630
  have row1631 : indexedFinalGate [4016, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1631
  have row1632 : indexedFinalGate [4016, 4056, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1632
  have row1633 : indexedFinalGate [4016, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1633
  have row1634 : indexedFinalGate [4016, 4056, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1634
  have row1635 : indexedFinalGate [4016, 4056, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1635
  have row1636 : indexedFinalGate [4016, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1636
  have row1637 : indexedFinalGate [4016, 4056, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1637
  have row1638 : indexedFinalGate [4016, 4056, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1638
  have row1639 : indexedFinalGate [4016, 4056, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1639
  have row1640 : indexedFinalGate [4016, 4056, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1640
  have row1641 : indexedFinalGate [4080, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1641
  have row1642 : indexedFinalGate [4080, 4056, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1642
  have row1643 : indexedFinalGate [4080, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1643
  have row1644 : indexedFinalGate [4080, 4056, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1644
  have row1645 : indexedFinalGate [4080, 4056, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1645
  have row1646 : indexedFinalGate [4080, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1646
  have row1647 : indexedFinalGate [4080, 4056, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1647
  have row1648 : indexedFinalGate [4080, 4056, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1648
  have row1649 : indexedFinalGate [4080, 4056, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1649
  have row1650 : indexedFinalGate [4080, 4056, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1650
  have row1651 : indexedFinalGate [4080, 4056, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1651
  have row1652 : indexedFinalGate [4080, 4056, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1652
  have row1653 : indexedFinalGate [4080, 4056, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1653
  have row1654 : indexedFinalGate [4080, 4056, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1654
  have row1655 : indexedFinalGate [4080, 4056, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1655
  have row1656 : indexedFinalGate [3600, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1656
  have row1657 : indexedFinalGate [3600, 4088, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1657
  have row1658 : indexedFinalGate [3856, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1658
  have row1659 : indexedFinalGate [3856, 4088, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1659
  have row1660 : indexedFinalGate [3856, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1660
  have row1661 : indexedFinalGate [3856, 4088, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1661
  have row1662 : indexedFinalGate [3856, 4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1662
  have row1663 : indexedFinalGate [3984, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1663
  have row1664 : indexedFinalGate [3984, 4088, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1664
  have row1665 : indexedFinalGate [3984, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1665
  have row1666 : indexedFinalGate [3984, 4088, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1666
  have row1667 : indexedFinalGate [3984, 4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1667
  have row1668 : indexedFinalGate [3984, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1668
  have row1669 : indexedFinalGate [3984, 4088, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1669
  have row1670 : indexedFinalGate [3984, 4088, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1670
  have row1671 : indexedFinalGate [3984, 4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1671
  simp only [residualRowsWindow23440, List.all_cons, List.all_nil, Bool.true_and, row1623, row1624, row1625, row1626, row1627, row1628, row1629, row1630, row1631, row1632, row1633, row1634, row1635, row1636, row1637, row1638, row1639, row1640, row1641, row1642, row1643, row1644, row1645, row1646, row1647, row1648, row1649, row1650, row1651, row1652, row1653, row1654, row1655, row1656, row1657, row1658, row1659, row1660, row1661, row1662, row1663, row1664, row1665, row1666, row1667, row1668, row1669, row1670, row1671]

#print axioms checked_window_23440_23568

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
