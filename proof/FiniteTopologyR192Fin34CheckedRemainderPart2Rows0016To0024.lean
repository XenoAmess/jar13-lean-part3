module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0016To0024
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0016Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0016 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0016 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0016Mark00]; decide +kernel

theorem checkedPart2Row0016Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0016 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0016 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0016Mark01]; decide +kernel

theorem checkedPart2Row0016Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0016 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0016 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0016Mark02]; decide +kernel

theorem checkedPart2Row0016Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0016 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0016 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0016Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0016 : indexedFinalGate seedPart2Row0016 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0016) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0016Mark00, checkedPart2Row0016Mark01, checkedPart2Row0016Mark02, checkedPart2Row0016Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0016

theorem checkedPart2Row0017Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0017 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0017 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0017Mark00]; decide +kernel

theorem checkedPart2Row0017Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0017 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0017 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0017Mark01]; decide +kernel

theorem checkedPart2Row0017Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0017 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0017 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0017Mark02]; decide +kernel

theorem checkedPart2Row0017Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0017 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0017 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0017Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0017 : indexedFinalGate seedPart2Row0017 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0017) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0017Mark00, checkedPart2Row0017Mark01, checkedPart2Row0017Mark02, checkedPart2Row0017Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0017

theorem checkedPart2Row0018Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0018 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0018 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0018Mark00]; decide +kernel

theorem checkedPart2Row0018Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0018 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0018 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0018Mark01]; decide +kernel

theorem checkedPart2Row0018Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0018 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0018 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0018Mark02]; decide +kernel

theorem checkedPart2Row0018Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0018 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0018 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0018Mark03]; decide +kernel

theorem checkedPart2Row0018Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0018 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0018 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0018Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0018 : indexedFinalGate seedPart2Row0018 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0018) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0018Mark00, checkedPart2Row0018Mark01, checkedPart2Row0018Mark02, checkedPart2Row0018Mark03, checkedPart2Row0018Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0018

theorem checkedPart2Row0019Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0019 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0019 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0019Mark00]; decide +kernel

theorem checkedPart2Row0019Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0019 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0019 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0019Mark01]; decide +kernel

theorem checkedPart2Row0019Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0019 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0019 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0019Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0019 : indexedFinalGate seedPart2Row0019 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0019) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0019Mark00, checkedPart2Row0019Mark01, checkedPart2Row0019Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0019

theorem checkedPart2Row0020Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0020 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0020 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0020Mark00]; decide +kernel

theorem checkedPart2Row0020Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0020 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0020 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0020Mark01]; decide +kernel

theorem checkedPart2Row0020Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0020 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0020 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0020Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0020 : indexedFinalGate seedPart2Row0020 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0020) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0020Mark00, checkedPart2Row0020Mark01, checkedPart2Row0020Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0020

theorem checkedPart2Row0021Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0021 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0021 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0021Mark00]; decide +kernel

theorem checkedPart2Row0021Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0021 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0021 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0021Mark01]; decide +kernel

theorem checkedPart2Row0021Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0021 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0021 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0021Mark02]; decide +kernel

theorem checkedPart2Row0021Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0021 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0021 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0021Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0021 : indexedFinalGate seedPart2Row0021 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0021) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0021Mark00, checkedPart2Row0021Mark01, checkedPart2Row0021Mark02, checkedPart2Row0021Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0021

theorem checkedPart2Row0022Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0022 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0022 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0022Mark00]; decide +kernel

theorem checkedPart2Row0022Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0022 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0022 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0022Mark01]; decide +kernel

theorem checkedPart2Row0022Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0022 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0022 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0022Mark02]; decide +kernel

theorem checkedPart2Row0022Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0022 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0022 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0022Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0022 : indexedFinalGate seedPart2Row0022 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0022) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0022Mark00, checkedPart2Row0022Mark01, checkedPart2Row0022Mark02, checkedPart2Row0022Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0022

theorem checkedPart2Row0023Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0023 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0023 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0023Mark00]; decide +kernel

theorem checkedPart2Row0023Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0023 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0023 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0023Mark01]; decide +kernel

theorem checkedPart2Row0023Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0023 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0023 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0023Mark02]; decide +kernel

theorem checkedPart2Row0023Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0023 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0023 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0023Mark03]; decide +kernel

theorem checkedPart2Row0023Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0023 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0023 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0023Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0023 : indexedFinalGate seedPart2Row0023 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0023) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0023Mark00, checkedPart2Row0023Mark01, checkedPart2Row0023Mark02, checkedPart2Row0023Mark03, checkedPart2Row0023Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0023

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
