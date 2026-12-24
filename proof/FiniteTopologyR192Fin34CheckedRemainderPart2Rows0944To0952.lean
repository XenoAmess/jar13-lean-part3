module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0944To0952
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0944Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0944 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0944 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0944Mark00]; decide +kernel

theorem checkedPart2Row0944Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0944 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0944 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0944Mark01]; decide +kernel

theorem checkedPart2Row0944Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0944 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0944 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0944Mark02]; decide +kernel

theorem checkedPart2Row0944Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0944 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0944 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0944Mark03]; decide +kernel

theorem checkedPart2Row0944Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0944 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0944 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0944Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0944 : indexedFinalGate seedPart2Row0944 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0944) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0944Mark00, checkedPart2Row0944Mark01, checkedPart2Row0944Mark02, checkedPart2Row0944Mark03, checkedPart2Row0944Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0944

theorem checkedPart2Row0945Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0945 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0945 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0945Mark00]; decide +kernel

theorem checkedPart2Row0945Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0945 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0945 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0945Mark01]; decide +kernel

theorem checkedPart2Row0945Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0945 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0945 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0945Mark02]; decide +kernel

theorem checkedPart2Row0945Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0945 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0945 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0945Mark03]; decide +kernel

theorem checkedPart2Row0945Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0945 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0945 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0945Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0945 : indexedFinalGate seedPart2Row0945 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0945) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0945Mark00, checkedPart2Row0945Mark01, checkedPart2Row0945Mark02, checkedPart2Row0945Mark03, checkedPart2Row0945Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0945

theorem checkedPart2Row0946Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0946 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0946 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0946Mark00]; decide +kernel

theorem checkedPart2Row0946Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0946 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0946 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0946Mark01]; decide +kernel

theorem checkedPart2Row0946Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0946 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0946 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0946Mark02]; decide +kernel

theorem checkedPart2Row0946Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0946 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0946 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0946Mark03]; decide +kernel

theorem checkedPart2Row0946Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0946 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0946 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0946Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0946 : indexedFinalGate seedPart2Row0946 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0946) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0946Mark00, checkedPart2Row0946Mark01, checkedPart2Row0946Mark02, checkedPart2Row0946Mark03, checkedPart2Row0946Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0946

theorem checkedPart2Row0947Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0947 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0947 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0947Mark00]; decide +kernel

theorem checkedPart2Row0947Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0947 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0947 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0947Mark01]; decide +kernel

theorem checkedPart2Row0947Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0947 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0947 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0947Mark02]; decide +kernel

theorem checkedPart2Row0947Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0947 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0947 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0947Mark03]; decide +kernel

theorem checkedPart2Row0947Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0947 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0947 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0947Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0947 : indexedFinalGate seedPart2Row0947 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0947) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0947Mark00, checkedPart2Row0947Mark01, checkedPart2Row0947Mark02, checkedPart2Row0947Mark03, checkedPart2Row0947Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0947

theorem checkedPart2Row0948Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0948 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0948 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0948Mark00]; decide +kernel

theorem checkedPart2Row0948Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0948 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0948 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0948Mark01]; decide +kernel

theorem checkedPart2Row0948Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0948 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0948 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0948Mark02]; decide +kernel

theorem checkedPart2Row0948Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0948 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0948 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0948Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0948 : indexedFinalGate seedPart2Row0948 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0948) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0948Mark00, checkedPart2Row0948Mark01, checkedPart2Row0948Mark02, checkedPart2Row0948Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0948

theorem checkedPart2Row0949Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0949 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0949 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0949Mark00]; decide +kernel

theorem checkedPart2Row0949Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0949 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0949 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0949Mark01]; decide +kernel

theorem checkedPart2Row0949Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0949 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0949 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0949Mark02]; decide +kernel

theorem checkedPart2Row0949Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0949 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0949 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0949Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0949 : indexedFinalGate seedPart2Row0949 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0949) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0949Mark00, checkedPart2Row0949Mark01, checkedPart2Row0949Mark02, checkedPart2Row0949Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0949

theorem checkedPart2Row0950Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0950 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0950 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0950Mark00]; decide +kernel

theorem checkedPart2Row0950Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0950 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0950 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0950Mark01]; decide +kernel

theorem checkedPart2Row0950Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0950 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0950 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0950Mark02]; decide +kernel

theorem checkedPart2Row0950Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0950 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0950 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0950Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0950 : indexedFinalGate seedPart2Row0950 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0950) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0950Mark00, checkedPart2Row0950Mark01, checkedPart2Row0950Mark02, checkedPart2Row0950Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0950

theorem checkedPart2Row0951Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0951 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0951 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0951Mark00]; decide +kernel

theorem checkedPart2Row0951Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0951 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0951 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0951Mark01]; decide +kernel

theorem checkedPart2Row0951Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0951 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0951 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0951Mark02]; decide +kernel

theorem checkedPart2Row0951Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0951 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0951 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0951Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0951 : indexedFinalGate seedPart2Row0951 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0951) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0951Mark00, checkedPart2Row0951Mark01, checkedPart2Row0951Mark02, checkedPart2Row0951Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0951

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
