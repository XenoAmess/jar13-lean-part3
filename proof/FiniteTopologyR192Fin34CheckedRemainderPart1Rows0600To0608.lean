module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0600To0608
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0600Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0600 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0600 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0600Mark00]; decide +kernel

theorem checkedPart1Row0600Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0600 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0600 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0600Mark01]; decide +kernel

theorem checkedPart1Row0600Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0600 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0600 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0600Mark02]; decide +kernel

theorem checkedPart1Row0600Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0600 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0600 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0600Mark03]; decide +kernel

theorem checkedPart1Row0600Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0600 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0600 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0600Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0600 : indexedFinalGate seedPart1Row0600 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0600) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0600Mark00, checkedPart1Row0600Mark01, checkedPart1Row0600Mark02, checkedPart1Row0600Mark03, checkedPart1Row0600Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0600

theorem checkedPart1Row0601Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0601 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0601 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0601Mark00]; decide +kernel

theorem checkedPart1Row0601Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0601 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0601 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0601Mark01]; decide +kernel

theorem checkedPart1Row0601Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0601 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0601 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0601Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0601 : indexedFinalGate seedPart1Row0601 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0601) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0601Mark00, checkedPart1Row0601Mark01, checkedPart1Row0601Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0601

theorem checkedPart1Row0602Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0602 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0602 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0602Mark00]; decide +kernel

theorem checkedPart1Row0602Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0602 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0602 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0602Mark01]; decide +kernel

theorem checkedPart1Row0602Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0602 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0602 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0602Mark02]; decide +kernel

theorem checkedPart1Row0602Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0602 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0602 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0602Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0602 : indexedFinalGate seedPart1Row0602 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0602) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0602Mark00, checkedPart1Row0602Mark01, checkedPart1Row0602Mark02, checkedPart1Row0602Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0602

theorem checkedPart1Row0603Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0603 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0603 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0603Mark00]; decide +kernel

theorem checkedPart1Row0603Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0603 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0603 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0603Mark01]; decide +kernel

theorem checkedPart1Row0603Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0603 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0603 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0603Mark02]; decide +kernel

theorem checkedPart1Row0603Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0603 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0603 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0603Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0603 : indexedFinalGate seedPart1Row0603 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0603) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0603Mark00, checkedPart1Row0603Mark01, checkedPart1Row0603Mark02, checkedPart1Row0603Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0603

theorem checkedPart1Row0604Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0604 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0604 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0604Mark00]; decide +kernel

theorem checkedPart1Row0604Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0604 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0604 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0604Mark01]; decide +kernel

theorem checkedPart1Row0604Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0604 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0604 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0604Mark02]; decide +kernel

theorem checkedPart1Row0604Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0604 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0604 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0604Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0604 : indexedFinalGate seedPart1Row0604 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0604) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0604Mark00, checkedPart1Row0604Mark01, checkedPart1Row0604Mark02, checkedPart1Row0604Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0604

theorem checkedPart1Row0605Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0605 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0605 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0605Mark00]; decide +kernel

theorem checkedPart1Row0605Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0605 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0605 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0605Mark01]; decide +kernel

theorem checkedPart1Row0605Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0605 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0605 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0605Mark02]; decide +kernel

theorem checkedPart1Row0605Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0605 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0605 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0605Mark03]; decide +kernel

theorem checkedPart1Row0605Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0605 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0605 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0605Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0605 : indexedFinalGate seedPart1Row0605 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0605) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0605Mark00, checkedPart1Row0605Mark01, checkedPart1Row0605Mark02, checkedPart1Row0605Mark03, checkedPart1Row0605Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0605

theorem checkedPart1Row0606Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0606 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0606 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0606Mark00]; decide +kernel

theorem checkedPart1Row0606Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0606 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0606 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0606Mark01]; decide +kernel

theorem checkedPart1Row0606Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0606 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0606 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0606Mark02]; decide +kernel

theorem checkedPart1Row0606Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0606 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0606 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0606Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0606 : indexedFinalGate seedPart1Row0606 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0606) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0606Mark00, checkedPart1Row0606Mark01, checkedPart1Row0606Mark02, checkedPart1Row0606Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0606

theorem checkedPart1Row0607Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0607 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0607 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0607Mark00]; decide +kernel

theorem checkedPart1Row0607Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0607 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0607 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0607Mark01]; decide +kernel

theorem checkedPart1Row0607Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0607 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0607 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0607Mark02]; decide +kernel

theorem checkedPart1Row0607Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0607 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0607 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0607Mark03]; decide +kernel

theorem checkedPart1Row0607Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0607 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0607 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0607Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0607 : indexedFinalGate seedPart1Row0607 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0607) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0607Mark00, checkedPart1Row0607Mark01, checkedPart1Row0607Mark02, checkedPart1Row0607Mark03, checkedPart1Row0607Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0607

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
