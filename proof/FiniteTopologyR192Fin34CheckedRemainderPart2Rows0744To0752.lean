module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0744To0752
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0744Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0744 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0744 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0744Mark00]; decide +kernel

theorem checkedPart2Row0744Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0744 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0744 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0744Mark01]; decide +kernel

theorem checkedPart2Row0744Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0744 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0744 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0744Mark02]; decide +kernel

theorem checkedPart2Row0744Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0744 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0744 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0744Mark03]; decide +kernel

theorem checkedPart2Row0744Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0744 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0744 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0744Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0744 : indexedFinalGate seedPart2Row0744 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0744) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0744Mark00, checkedPart2Row0744Mark01, checkedPart2Row0744Mark02, checkedPart2Row0744Mark03, checkedPart2Row0744Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0744

theorem checkedPart2Row0745Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0745 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0745 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0745Mark00]; decide +kernel

theorem checkedPart2Row0745Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0745 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0745 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0745Mark01]; decide +kernel

theorem checkedPart2Row0745Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0745 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0745 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0745Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0745 : indexedFinalGate seedPart2Row0745 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0745) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0745Mark00, checkedPart2Row0745Mark01, checkedPart2Row0745Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0745

theorem checkedPart2Row0746Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0746 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0746 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0746Mark00]; decide +kernel

theorem checkedPart2Row0746Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0746 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0746 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0746Mark01]; decide +kernel

theorem checkedPart2Row0746Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0746 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0746 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0746Mark02]; decide +kernel

theorem checkedPart2Row0746Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0746 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0746 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0746Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0746 : indexedFinalGate seedPart2Row0746 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0746) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0746Mark00, checkedPart2Row0746Mark01, checkedPart2Row0746Mark02, checkedPart2Row0746Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0746

theorem checkedPart2Row0747Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0747 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0747 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0747Mark00]; decide +kernel

theorem checkedPart2Row0747Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0747 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0747 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0747Mark01]; decide +kernel

theorem checkedPart2Row0747Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0747 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0747 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0747Mark02]; decide +kernel

theorem checkedPart2Row0747Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0747 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0747 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0747Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0747 : indexedFinalGate seedPart2Row0747 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0747) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0747Mark00, checkedPart2Row0747Mark01, checkedPart2Row0747Mark02, checkedPart2Row0747Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0747

theorem checkedPart2Row0748Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0748 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0748 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0748Mark00]; decide +kernel

theorem checkedPart2Row0748Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0748 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0748 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0748Mark01]; decide +kernel

theorem checkedPart2Row0748Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0748 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0748 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0748Mark02]; decide +kernel

theorem checkedPart2Row0748Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0748 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0748 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0748Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0748 : indexedFinalGate seedPart2Row0748 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0748) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0748Mark00, checkedPart2Row0748Mark01, checkedPart2Row0748Mark02, checkedPart2Row0748Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0748

theorem checkedPart2Row0749Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0749 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0749 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0749Mark00]; decide +kernel

theorem checkedPart2Row0749Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0749 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0749 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0749Mark01]; decide +kernel

theorem checkedPart2Row0749Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0749 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0749 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0749Mark02]; decide +kernel

theorem checkedPart2Row0749Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0749 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0749 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0749Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0749 : indexedFinalGate seedPart2Row0749 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0749) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0749Mark00, checkedPart2Row0749Mark01, checkedPart2Row0749Mark02, checkedPart2Row0749Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0749

theorem checkedPart2Row0750Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0750 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0750 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0750Mark00]; decide +kernel

theorem checkedPart2Row0750Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0750 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0750 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0750Mark01]; decide +kernel

theorem checkedPart2Row0750Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0750 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0750 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0750Mark02]; decide +kernel

theorem checkedPart2Row0750Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0750 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0750 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0750Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0750 : indexedFinalGate seedPart2Row0750 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0750) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0750Mark00, checkedPart2Row0750Mark01, checkedPart2Row0750Mark02, checkedPart2Row0750Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0750

theorem checkedPart2Row0751Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0751 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0751 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0751Mark00]; decide +kernel

theorem checkedPart2Row0751Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0751 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0751 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0751Mark01]; decide +kernel

theorem checkedPart2Row0751Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0751 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0751 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0751Mark02]; decide +kernel

theorem checkedPart2Row0751Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0751 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0751 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0751Mark03]; decide +kernel

theorem checkedPart2Row0751Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0751 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0751 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0751Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0751 : indexedFinalGate seedPart2Row0751 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0751) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0751Mark00, checkedPart2Row0751Mark01, checkedPart2Row0751Mark02, checkedPart2Row0751Mark03, checkedPart2Row0751Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0751

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
