module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0096To0104
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0096Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0096 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0096 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0096Mark00]; decide +kernel

theorem checkedPart1Row0096Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0096 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0096 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0096Mark01]; decide +kernel

theorem checkedPart1Row0096Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0096 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0096 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0096Mark02]; decide +kernel

theorem checkedPart1Row0096Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0096 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0096 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0096Mark03]; decide +kernel

theorem checkedPart1Row0096Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0096 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0096 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0096Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0096 : indexedFinalGate seedPart1Row0096 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0096) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0096Mark00, checkedPart1Row0096Mark01, checkedPart1Row0096Mark02, checkedPart1Row0096Mark03, checkedPart1Row0096Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0096

theorem checkedPart1Row0097Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0097 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0097 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0097Mark00]; decide +kernel

theorem checkedPart1Row0097Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0097 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0097 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0097Mark01]; decide +kernel

theorem checkedPart1Row0097Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0097 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0097 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0097Mark02]; decide +kernel

theorem checkedPart1Row0097Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0097 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0097 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0097Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0097 : indexedFinalGate seedPart1Row0097 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0097) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0097Mark00, checkedPart1Row0097Mark01, checkedPart1Row0097Mark02, checkedPart1Row0097Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0097

theorem checkedPart1Row0098Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0098 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0098 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0098Mark00]; decide +kernel

theorem checkedPart1Row0098Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0098 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0098 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0098Mark01]; decide +kernel

theorem checkedPart1Row0098Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0098 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0098 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0098Mark02]; decide +kernel

theorem checkedPart1Row0098Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0098 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0098 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0098Mark03]; decide +kernel

theorem checkedPart1Row0098Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0098 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0098 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0098Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0098 : indexedFinalGate seedPart1Row0098 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0098) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0098Mark00, checkedPart1Row0098Mark01, checkedPart1Row0098Mark02, checkedPart1Row0098Mark03, checkedPart1Row0098Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0098

theorem checkedPart1Row0099Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0099 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0099 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0099Mark00]; decide +kernel

theorem checkedPart1Row0099Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0099 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0099 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0099Mark01]; decide +kernel

theorem checkedPart1Row0099Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0099 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0099 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0099Mark02]; decide +kernel

theorem checkedPart1Row0099Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0099 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0099 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0099Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0099 : indexedFinalGate seedPart1Row0099 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0099) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0099Mark00, checkedPart1Row0099Mark01, checkedPart1Row0099Mark02, checkedPart1Row0099Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0099

theorem checkedPart1Row0100Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0100 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0100 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0100Mark00]; decide +kernel

theorem checkedPart1Row0100Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0100 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0100 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0100Mark01]; decide +kernel

theorem checkedPart1Row0100Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0100 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0100 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0100Mark02]; decide +kernel

theorem checkedPart1Row0100Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0100 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0100 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0100Mark03]; decide +kernel

theorem checkedPart1Row0100Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0100 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0100 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0100Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0100 : indexedFinalGate seedPart1Row0100 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0100) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0100Mark00, checkedPart1Row0100Mark01, checkedPart1Row0100Mark02, checkedPart1Row0100Mark03, checkedPart1Row0100Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0100

theorem checkedPart1Row0101Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0101 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0101 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0101Mark00]; decide +kernel

theorem checkedPart1Row0101Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0101 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0101 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0101Mark01]; decide +kernel

theorem checkedPart1Row0101Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0101 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0101 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0101Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0101 : indexedFinalGate seedPart1Row0101 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0101) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0101Mark00, checkedPart1Row0101Mark01, checkedPart1Row0101Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0101

theorem checkedPart1Row0102Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0102 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0102 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0102Mark00]; decide +kernel

theorem checkedPart1Row0102Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0102 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0102 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0102Mark01]; decide +kernel

theorem checkedPart1Row0102Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0102 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0102 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0102Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0102 : indexedFinalGate seedPart1Row0102 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0102) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0102Mark00, checkedPart1Row0102Mark01, checkedPart1Row0102Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0102

theorem checkedPart1Row0103Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0103 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0103 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0103Mark00]; decide +kernel

theorem checkedPart1Row0103Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0103 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0103 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0103Mark01]; decide +kernel

theorem checkedPart1Row0103Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0103 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0103 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0103Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0103 : indexedFinalGate seedPart1Row0103 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0103) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0103Mark00, checkedPart1Row0103Mark01, checkedPart1Row0103Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0103

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
