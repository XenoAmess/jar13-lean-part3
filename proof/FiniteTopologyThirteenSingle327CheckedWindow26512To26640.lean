module

public import FiniteTopologyThirteenSingle327Gate26512To26640
public import FiniteTopologyThirteenSingle327Residual1921To1929Checked
public import FiniteTopologyThirteenSingle327Residual1929To1937Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_26512_26640 : ((third.drop 8512).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_26512_26640]
  have row1921 : indexedFinalGate [3192, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1921
  have row1922 : indexedFinalGate [3704, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1922
  have row1923 : indexedFinalGate [3704, 3992, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1923
  have row1924 : indexedFinalGate [3128, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1924
  have row1925 : indexedFinalGate [3640, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1925
  have row1926 : indexedFinalGate [3640, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1926
  have row1927 : indexedFinalGate [3896, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1927
  have row1928 : indexedFinalGate [3896, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1928
  have row1929 : indexedFinalGate [3896, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1929
  have row1930 : indexedFinalGate [4024, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1930
  have row1931 : indexedFinalGate [4024, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1931
  have row1932 : indexedFinalGate [4024, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1932
  have row1933 : indexedFinalGate [4024, 4056, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1933
  have row1934 : indexedFinalGate [3096, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1934
  have row1935 : indexedFinalGate [3608, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1935
  have row1936 : indexedFinalGate [3608, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1936
  simp only [residualRowsWindow26512, List.all_cons, List.all_nil, Bool.true_and, row1921, row1922, row1923, row1924, row1925, row1926, row1927, row1928, row1929, row1930, row1931, row1932, row1933, row1934, row1935, row1936]

#print axioms checked_window_26512_26640

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
