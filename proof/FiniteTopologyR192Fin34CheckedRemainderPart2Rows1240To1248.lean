module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1240To1248
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1240Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1240 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1240 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1240Mark01]; decide +kernel

theorem checkedPart2Row1240Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1240 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1240 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1240Mark02]; decide +kernel

theorem checkedPart2Row1240Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1240 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1240 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1240Mark03]; decide +kernel

theorem checkedPart2Row1240Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1240 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1240 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1240Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1240 : indexedFinalGate seedPart2Row1240 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1240) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1240Mark01, checkedPart2Row1240Mark02, checkedPart2Row1240Mark03, checkedPart2Row1240Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1240

theorem checkedPart2Row1241Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1241 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1241 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1241Mark00]; decide +kernel

theorem checkedPart2Row1241Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1241 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1241 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1241Mark01]; decide +kernel

theorem checkedPart2Row1241Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1241 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1241 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1241Mark02]; decide +kernel

theorem checkedPart2Row1241Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1241 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1241 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1241Mark03]; decide +kernel

theorem checkedPart2Row1241Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1241 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1241 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1241Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1241 : indexedFinalGate seedPart2Row1241 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1241) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1241Mark00, checkedPart2Row1241Mark01, checkedPart2Row1241Mark02, checkedPart2Row1241Mark03, checkedPart2Row1241Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1241

theorem checkedPart2Row1242Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1242 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1242 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1242Mark00]; decide +kernel

theorem checkedPart2Row1242Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1242 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1242 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1242Mark01]; decide +kernel

theorem checkedPart2Row1242Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1242 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1242 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1242Mark02]; decide +kernel

theorem checkedPart2Row1242Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1242 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1242 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1242Mark03]; decide +kernel

theorem checkedPart2Row1242Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1242 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1242 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1242Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1242 : indexedFinalGate seedPart2Row1242 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1242) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1242Mark00, checkedPart2Row1242Mark01, checkedPart2Row1242Mark02, checkedPart2Row1242Mark03, checkedPart2Row1242Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1242

theorem checkedPart2Row1243Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1243 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1243 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1243Mark00]; decide +kernel

theorem checkedPart2Row1243Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1243 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1243 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1243Mark01]; decide +kernel

theorem checkedPart2Row1243Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1243 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1243 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1243Mark02]; decide +kernel

theorem checkedPart2Row1243Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1243 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1243 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1243Mark03]; decide +kernel

theorem checkedPart2Row1243Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1243 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1243 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1243Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1243 : indexedFinalGate seedPart2Row1243 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1243) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1243Mark00, checkedPart2Row1243Mark01, checkedPart2Row1243Mark02, checkedPart2Row1243Mark03, checkedPart2Row1243Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1243

theorem checkedPart2Row1244Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1244 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1244 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1244Mark00]; decide +kernel

theorem checkedPart2Row1244Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1244 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1244 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1244Mark01]; decide +kernel

theorem checkedPart2Row1244Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1244 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1244 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1244Mark02]; decide +kernel

theorem checkedPart2Row1244Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1244 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1244 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1244Mark03]; decide +kernel

theorem checkedPart2Row1244Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1244 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1244 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1244Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1244 : indexedFinalGate seedPart2Row1244 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1244) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1244Mark00, checkedPart2Row1244Mark01, checkedPart2Row1244Mark02, checkedPart2Row1244Mark03, checkedPart2Row1244Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1244

theorem checkedPart2Row1245Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1245 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1245 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1245Mark00]; decide +kernel

theorem checkedPart2Row1245Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1245 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1245 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1245Mark01]; decide +kernel

theorem checkedPart2Row1245Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1245 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1245 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1245Mark02]; decide +kernel

theorem checkedPart2Row1245Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1245 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1245 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1245Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1245 : indexedFinalGate seedPart2Row1245 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1245) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1245Mark00, checkedPart2Row1245Mark01, checkedPart2Row1245Mark02, checkedPart2Row1245Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1245

theorem checkedPart2Row1246Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1246 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1246 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1246Mark00]; decide +kernel

theorem checkedPart2Row1246Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1246 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1246 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1246Mark01]; decide +kernel

theorem checkedPart2Row1246Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1246 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1246 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1246Mark02]; decide +kernel

theorem checkedPart2Row1246Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1246 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1246 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1246Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1246 : indexedFinalGate seedPart2Row1246 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1246) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1246Mark00, checkedPart2Row1246Mark01, checkedPart2Row1246Mark02, checkedPart2Row1246Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1246

theorem checkedPart2Row1247Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1247 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1247 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1247Mark00]; decide +kernel

theorem checkedPart2Row1247Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1247 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1247 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1247Mark01]; decide +kernel

theorem checkedPart2Row1247Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1247 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1247 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1247Mark02]; decide +kernel

theorem checkedPart2Row1247Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1247 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1247 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1247Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1247 : indexedFinalGate seedPart2Row1247 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1247) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1247Mark00, checkedPart2Row1247Mark01, checkedPart2Row1247Mark02, checkedPart2Row1247Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1247

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
