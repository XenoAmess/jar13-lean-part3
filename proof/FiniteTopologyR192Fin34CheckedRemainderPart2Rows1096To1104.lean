module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1096To1104
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1096Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1096 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1096 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1096Mark00]; decide +kernel

theorem checkedPart2Row1096Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1096 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1096 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1096Mark01]; decide +kernel

theorem checkedPart2Row1096Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1096 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1096 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1096Mark02]; decide +kernel

theorem checkedPart2Row1096Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1096 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1096 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1096Mark03]; decide +kernel

theorem checkedPart2Row1096Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1096 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1096 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1096Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1096 : indexedFinalGate seedPart2Row1096 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1096) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1096Mark00, checkedPart2Row1096Mark01, checkedPart2Row1096Mark02, checkedPart2Row1096Mark03, checkedPart2Row1096Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1096

theorem checkedPart2Row1097Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1097 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1097 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1097Mark01]; decide +kernel

theorem checkedPart2Row1097Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1097 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1097 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1097Mark02]; decide +kernel

theorem checkedPart2Row1097Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1097 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1097 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1097Mark03]; decide +kernel

theorem checkedPart2Row1097Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1097 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1097 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1097Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1097 : indexedFinalGate seedPart2Row1097 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1097) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1097Mark01, checkedPart2Row1097Mark02, checkedPart2Row1097Mark03, checkedPart2Row1097Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1097

theorem checkedPart2Row1098Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1098 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1098 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1098Mark00]; decide +kernel

theorem checkedPart2Row1098Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1098 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1098 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1098Mark01]; decide +kernel

theorem checkedPart2Row1098Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1098 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1098 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1098Mark02]; decide +kernel

theorem checkedPart2Row1098Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1098 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1098 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1098Mark03]; decide +kernel

theorem checkedPart2Row1098Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1098 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1098 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1098Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1098 : indexedFinalGate seedPart2Row1098 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1098) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1098Mark00, checkedPart2Row1098Mark01, checkedPart2Row1098Mark02, checkedPart2Row1098Mark03, checkedPart2Row1098Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1098

theorem checkedPart2Row1099Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1099 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1099 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1099Mark00]; decide +kernel

theorem checkedPart2Row1099Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1099 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1099 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1099Mark01]; decide +kernel

theorem checkedPart2Row1099Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1099 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1099 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1099Mark02]; decide +kernel

theorem checkedPart2Row1099Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1099 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1099 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1099Mark03]; decide +kernel

theorem checkedPart2Row1099Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1099 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1099 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1099Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1099 : indexedFinalGate seedPart2Row1099 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1099) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1099Mark00, checkedPart2Row1099Mark01, checkedPart2Row1099Mark02, checkedPart2Row1099Mark03, checkedPart2Row1099Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1099

theorem checkedPart2Row1100Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1100 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1100 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1100Mark00]; decide +kernel

theorem checkedPart2Row1100Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1100 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1100 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1100Mark01]; decide +kernel

theorem checkedPart2Row1100Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1100 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1100 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1100Mark02]; decide +kernel

theorem checkedPart2Row1100Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1100 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1100 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1100Mark03]; decide +kernel

theorem checkedPart2Row1100Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1100 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1100 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1100Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1100 : indexedFinalGate seedPart2Row1100 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1100) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1100Mark00, checkedPart2Row1100Mark01, checkedPart2Row1100Mark02, checkedPart2Row1100Mark03, checkedPart2Row1100Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1100

theorem checkedPart2Row1101Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1101 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1101 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1101Mark00]; decide +kernel

theorem checkedPart2Row1101Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1101 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1101 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1101Mark01]; decide +kernel

theorem checkedPart2Row1101Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1101 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1101 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1101Mark02]; decide +kernel

theorem checkedPart2Row1101Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1101 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1101 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1101Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1101 : indexedFinalGate seedPart2Row1101 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1101) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1101Mark00, checkedPart2Row1101Mark01, checkedPart2Row1101Mark02, checkedPart2Row1101Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1101

theorem checkedPart2Row1102Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1102 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1102 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1102Mark00]; decide +kernel

theorem checkedPart2Row1102Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1102 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1102 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1102Mark01]; decide +kernel

theorem checkedPart2Row1102Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1102 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1102 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1102Mark02]; decide +kernel

theorem checkedPart2Row1102Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1102 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1102 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1102Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1102 : indexedFinalGate seedPart2Row1102 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1102) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1102Mark00, checkedPart2Row1102Mark01, checkedPart2Row1102Mark02, checkedPart2Row1102Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1102

theorem checkedPart2Row1103Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1103 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1103 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1103Mark00]; decide +kernel

theorem checkedPart2Row1103Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1103 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1103 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1103Mark01]; decide +kernel

theorem checkedPart2Row1103Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1103 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1103 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1103Mark02]; decide +kernel

theorem checkedPart2Row1103Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1103 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1103 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1103Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1103 : indexedFinalGate seedPart2Row1103 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1103) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1103Mark00, checkedPart2Row1103Mark01, checkedPart2Row1103Mark02, checkedPart2Row1103Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1103

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
