module

public import FiniteTopologyThirteenSingle327Gate26640To26664
public import FiniteTopologyThirteenSingle327Residual1937To1945Checked
public import FiniteTopologyThirteenSingle327Residual1945To1953Checked
public import FiniteTopologyThirteenSingle327Residual1953To1955Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_26640_26664 : ((third.drop 8640).take 24).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_26640_26664]
  have row1937 : indexedFinalGate [3864, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1937
  have row1938 : indexedFinalGate [3864, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1938
  have row1939 : indexedFinalGate [3864, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1939
  have row1940 : indexedFinalGate [3992, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1940
  have row1941 : indexedFinalGate [3992, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1941
  have row1942 : indexedFinalGate [3992, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1942
  have row1943 : indexedFinalGate [3992, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1943
  have row1944 : indexedFinalGate [4056, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1944
  have row1945 : indexedFinalGate [4056, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1945
  have row1946 : indexedFinalGate [4056, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1946
  have row1947 : indexedFinalGate [4056, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1947
  have row1948 : indexedFinalGate [4056, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1948
  have row1949 : indexedFinalGate [4088, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1949
  have row1950 : indexedFinalGate [4088, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1950
  have row1951 : indexedFinalGate [4088, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1951
  have row1952 : indexedFinalGate [4088, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1952
  have row1953 : indexedFinalGate [4088, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1953
  have row1954 : indexedFinalGate [4088, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1954
  simp only [residualRowsWindow26640, List.all_cons, List.all_nil, Bool.true_and, row1937, row1938, row1939, row1940, row1941, row1942, row1943, row1944, row1945, row1946, row1947, row1948, row1949, row1950, row1951, row1952, row1953, row1954]

#print axioms checked_window_26640_26664

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
