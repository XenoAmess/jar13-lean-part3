module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1152To1160
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1152Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1152 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1152 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1152Mark01]; decide +kernel

theorem checkedPart2Row1152Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1152 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1152 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1152Mark02]; decide +kernel

theorem checkedPart2Row1152Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1152 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1152 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1152Mark03]; decide +kernel

theorem checkedPart2Row1152Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1152 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1152 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1152Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1152 : indexedFinalGate seedPart2Row1152 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1152) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1152Mark01, checkedPart2Row1152Mark02, checkedPart2Row1152Mark03, checkedPart2Row1152Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1152

theorem checkedPart2Row1153Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1153 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1153 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1153Mark00]; decide +kernel

theorem checkedPart2Row1153Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1153 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1153 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1153Mark01]; decide +kernel

theorem checkedPart2Row1153Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1153 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1153 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1153Mark02]; decide +kernel

theorem checkedPart2Row1153Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1153 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1153 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1153Mark03]; decide +kernel

theorem checkedPart2Row1153Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1153 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1153 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1153Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1153 : indexedFinalGate seedPart2Row1153 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1153) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1153Mark00, checkedPart2Row1153Mark01, checkedPart2Row1153Mark02, checkedPart2Row1153Mark03, checkedPart2Row1153Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1153

theorem checkedPart2Row1154Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1154 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1154 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1154Mark00]; decide +kernel

theorem checkedPart2Row1154Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1154 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1154 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1154Mark01]; decide +kernel

theorem checkedPart2Row1154Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1154 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1154 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1154Mark02]; decide +kernel

theorem checkedPart2Row1154Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1154 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1154 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1154Mark03]; decide +kernel

theorem checkedPart2Row1154Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1154 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1154 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1154Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1154 : indexedFinalGate seedPart2Row1154 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1154) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1154Mark00, checkedPart2Row1154Mark01, checkedPart2Row1154Mark02, checkedPart2Row1154Mark03, checkedPart2Row1154Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1154

theorem checkedPart2Row1155Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1155 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1155 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1155Mark00]; decide +kernel

theorem checkedPart2Row1155Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1155 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1155 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1155Mark01]; decide +kernel

theorem checkedPart2Row1155Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1155 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1155 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1155Mark02]; decide +kernel

theorem checkedPart2Row1155Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1155 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1155 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1155Mark03]; decide +kernel

theorem checkedPart2Row1155Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1155 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1155 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1155Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1155 : indexedFinalGate seedPart2Row1155 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1155) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1155Mark00, checkedPart2Row1155Mark01, checkedPart2Row1155Mark02, checkedPart2Row1155Mark03, checkedPart2Row1155Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1155

theorem checkedPart2Row1156Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1156 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1156 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1156Mark00]; decide +kernel

theorem checkedPart2Row1156Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1156 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1156 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1156Mark01]; decide +kernel

theorem checkedPart2Row1156Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1156 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1156 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1156Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1156 : indexedFinalGate seedPart2Row1156 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1156) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1156Mark00, checkedPart2Row1156Mark01, checkedPart2Row1156Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1156

theorem checkedPart2Row1157Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1157 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1157 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1157Mark00]; decide +kernel

theorem checkedPart2Row1157Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1157 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1157 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1157Mark01]; decide +kernel

theorem checkedPart2Row1157Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1157 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1157 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1157Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1157 : indexedFinalGate seedPart2Row1157 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1157) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1157Mark00, checkedPart2Row1157Mark01, checkedPart2Row1157Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1157

theorem checkedPart2Row1158Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1158 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1158 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1158Mark00]; decide +kernel

theorem checkedPart2Row1158Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1158 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1158 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1158Mark01]; decide +kernel

theorem checkedPart2Row1158Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1158 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1158 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1158Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1158 : indexedFinalGate seedPart2Row1158 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1158) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1158Mark00, checkedPart2Row1158Mark01, checkedPart2Row1158Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1158

theorem checkedPart2Row1159Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1159 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1159 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1159Mark00]; decide +kernel

theorem checkedPart2Row1159Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1159 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1159 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1159Mark01]; decide +kernel

theorem checkedPart2Row1159Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1159 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1159 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1159Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1159 : indexedFinalGate seedPart2Row1159 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1159) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1159Mark00, checkedPart2Row1159Mark01, checkedPart2Row1159Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1159

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
