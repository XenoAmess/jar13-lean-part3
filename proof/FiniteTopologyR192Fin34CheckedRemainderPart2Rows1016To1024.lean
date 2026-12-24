module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1016To1024
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1016Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1016 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1016 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1016Mark00]; decide +kernel

theorem checkedPart2Row1016Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1016 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1016 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1016Mark01]; decide +kernel

theorem checkedPart2Row1016Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1016 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1016 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1016Mark02]; decide +kernel

theorem checkedPart2Row1016Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1016 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1016 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1016Mark03]; decide +kernel

theorem checkedPart2Row1016Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1016 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1016 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1016Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1016 : indexedFinalGate seedPart2Row1016 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1016) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1016Mark00, checkedPart2Row1016Mark01, checkedPart2Row1016Mark02, checkedPart2Row1016Mark03, checkedPart2Row1016Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1016

theorem checkedPart2Row1017Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1017 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1017 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1017Mark01]; decide +kernel

theorem checkedPart2Row1017Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1017 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1017 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1017Mark02]; decide +kernel

theorem checkedPart2Row1017Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1017 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1017 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1017Mark03]; decide +kernel

theorem checkedPart2Row1017Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1017 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1017 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1017Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1017 : indexedFinalGate seedPart2Row1017 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1017) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1017Mark01, checkedPart2Row1017Mark02, checkedPart2Row1017Mark03, checkedPart2Row1017Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1017

theorem checkedPart2Row1018Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1018 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1018 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1018Mark00]; decide +kernel

theorem checkedPart2Row1018Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1018 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1018 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1018Mark01]; decide +kernel

theorem checkedPart2Row1018Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1018 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1018 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1018Mark02]; decide +kernel

theorem checkedPart2Row1018Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1018 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1018 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1018Mark03]; decide +kernel

theorem checkedPart2Row1018Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1018 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1018 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1018Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1018 : indexedFinalGate seedPart2Row1018 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1018) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1018Mark00, checkedPart2Row1018Mark01, checkedPart2Row1018Mark02, checkedPart2Row1018Mark03, checkedPart2Row1018Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1018

theorem checkedPart2Row1019Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1019 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1019 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1019Mark00]; decide +kernel

theorem checkedPart2Row1019Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1019 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1019 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1019Mark01]; decide +kernel

theorem checkedPart2Row1019Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1019 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1019 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1019Mark02]; decide +kernel

theorem checkedPart2Row1019Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1019 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1019 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1019Mark03]; decide +kernel

theorem checkedPart2Row1019Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1019 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1019 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1019Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1019 : indexedFinalGate seedPart2Row1019 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1019) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1019Mark00, checkedPart2Row1019Mark01, checkedPart2Row1019Mark02, checkedPart2Row1019Mark03, checkedPart2Row1019Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1019

theorem checkedPart2Row1020Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1020 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1020 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1020Mark00]; decide +kernel

theorem checkedPart2Row1020Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1020 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1020 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1020Mark01]; decide +kernel

theorem checkedPart2Row1020Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1020 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1020 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1020Mark02]; decide +kernel

theorem checkedPart2Row1020Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1020 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1020 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1020Mark03]; decide +kernel

theorem checkedPart2Row1020Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1020 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1020 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1020Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1020 : indexedFinalGate seedPart2Row1020 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1020) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1020Mark00, checkedPart2Row1020Mark01, checkedPart2Row1020Mark02, checkedPart2Row1020Mark03, checkedPart2Row1020Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1020

theorem checkedPart2Row1021Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1021 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1021 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1021Mark00]; decide +kernel

theorem checkedPart2Row1021Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1021 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1021 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1021Mark01]; decide +kernel

theorem checkedPart2Row1021Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1021 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1021 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1021Mark02]; decide +kernel

theorem checkedPart2Row1021Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1021 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1021 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1021Mark03]; decide +kernel

theorem checkedPart2Row1021Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1021 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1021 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1021Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1021 : indexedFinalGate seedPart2Row1021 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1021) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1021Mark00, checkedPart2Row1021Mark01, checkedPart2Row1021Mark02, checkedPart2Row1021Mark03, checkedPart2Row1021Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1021

theorem checkedPart2Row1022Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1022 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1022 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1022Mark00]; decide +kernel

theorem checkedPart2Row1022Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1022 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1022 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1022Mark01]; decide +kernel

theorem checkedPart2Row1022Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1022 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1022 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1022Mark02]; decide +kernel

theorem checkedPart2Row1022Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1022 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1022 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1022Mark03]; decide +kernel

theorem checkedPart2Row1022Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1022 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1022 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1022Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1022 : indexedFinalGate seedPart2Row1022 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1022) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1022Mark00, checkedPart2Row1022Mark01, checkedPart2Row1022Mark02, checkedPart2Row1022Mark03, checkedPart2Row1022Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1022

theorem checkedPart2Row1023Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1023 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1023 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1023Mark01]; decide +kernel

theorem checkedPart2Row1023Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1023 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1023 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1023Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1023 : indexedFinalGate seedPart2Row1023 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1023) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1023Mark01, checkedPart2Row1023Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1023

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
