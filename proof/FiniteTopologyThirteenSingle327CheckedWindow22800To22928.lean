module

public import FiniteTopologyThirteenSingle327Gate22800To22928
public import FiniteTopologyThirteenSingle327Residual1560To1568Checked
public import FiniteTopologyThirteenSingle327Residual1568To1576Checked
public import FiniteTopologyThirteenSingle327Residual1576To1584Checked
public import FiniteTopologyThirteenSingle327Residual1584To1590Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_22800_22928 : ((third.drop 4800).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_22800_22928]
  have row1560 : indexedFinalGate [992, 4088, 4088, 3072, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1560
  have row1561 : indexedFinalGate [3040, 4088, 4088, 3072, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1561
  have row1562 : indexedFinalGate [4064, 4088, 4088, 3072, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1562
  have row1563 : indexedFinalGate [480, 4088, 4088, 3584, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1563
  have row1564 : indexedFinalGate [2528, 4088, 4088, 3584, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1564
  have row1565 : indexedFinalGate [3552, 4088, 4088, 3584, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1565
  have row1566 : indexedFinalGate [4064, 4088, 4088, 3584, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1566
  have row1567 : indexedFinalGate [224, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1567
  have row1568 : indexedFinalGate [2272, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1568
  have row1569 : indexedFinalGate [3296, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1569
  have row1570 : indexedFinalGate [3808, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1570
  have row1571 : indexedFinalGate [4064, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1571
  have row1572 : indexedFinalGate [96, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1572
  have row1573 : indexedFinalGate [2144, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1573
  have row1574 : indexedFinalGate [3168, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1574
  have row1575 : indexedFinalGate [3680, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1575
  have row1576 : indexedFinalGate [3936, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1576
  have row1577 : indexedFinalGate [4064, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1577
  have row1578 : indexedFinalGate [2080, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1578
  have row1579 : indexedFinalGate [3104, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1579
  have row1580 : indexedFinalGate [3616, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1580
  have row1581 : indexedFinalGate [3872, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1581
  have row1582 : indexedFinalGate [4000, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1582
  have row1583 : indexedFinalGate [4064, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1583
  have row1584 : indexedFinalGate [3072, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1584
  have row1585 : indexedFinalGate [3584, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1585
  have row1586 : indexedFinalGate [3840, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1586
  have row1587 : indexedFinalGate [3968, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1587
  have row1588 : indexedFinalGate [4032, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1588
  have row1589 : indexedFinalGate [4064, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1589
  simp only [residualRowsWindow22800, List.all_cons, List.all_nil, Bool.true_and, row1560, row1561, row1562, row1563, row1564, row1565, row1566, row1567, row1568, row1569, row1570, row1571, row1572, row1573, row1574, row1575, row1576, row1577, row1578, row1579, row1580, row1581, row1582, row1583, row1584, row1585, row1586, row1587, row1588, row1589]

#print axioms checked_window_22800_22928

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
