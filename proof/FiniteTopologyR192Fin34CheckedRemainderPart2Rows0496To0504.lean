module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0496To0504
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0496Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0496 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0496 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0496Mark00]; decide +kernel

theorem checkedPart2Row0496Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0496 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0496 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0496Mark01]; decide +kernel

theorem checkedPart2Row0496Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0496 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0496 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0496Mark02]; decide +kernel

theorem checkedPart2Row0496Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0496 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0496 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0496Mark03]; decide +kernel

theorem checkedPart2Row0496Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0496 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0496 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0496Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0496 : indexedFinalGate seedPart2Row0496 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0496) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0496Mark00, checkedPart2Row0496Mark01, checkedPart2Row0496Mark02, checkedPart2Row0496Mark03, checkedPart2Row0496Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0496

theorem checkedPart2Row0497Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0497 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0497 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0497Mark00]; decide +kernel

theorem checkedPart2Row0497Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0497 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0497 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0497Mark01]; decide +kernel

theorem checkedPart2Row0497Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0497 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0497 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0497Mark02]; decide +kernel

theorem checkedPart2Row0497Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0497 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0497 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0497Mark03]; decide +kernel

theorem checkedPart2Row0497Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0497 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0497 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0497Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0497 : indexedFinalGate seedPart2Row0497 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0497) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0497Mark00, checkedPart2Row0497Mark01, checkedPart2Row0497Mark02, checkedPart2Row0497Mark03, checkedPart2Row0497Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0497

theorem checkedPart2Row0498Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0498 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0498 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0498Mark00]; decide +kernel

theorem checkedPart2Row0498Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0498 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0498 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0498Mark01]; decide +kernel

theorem checkedPart2Row0498Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0498 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0498 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0498Mark02]; decide +kernel

theorem checkedPart2Row0498Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0498 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0498 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0498Mark03]; decide +kernel

theorem checkedPart2Row0498Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0498 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0498 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0498Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0498 : indexedFinalGate seedPart2Row0498 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0498) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0498Mark00, checkedPart2Row0498Mark01, checkedPart2Row0498Mark02, checkedPart2Row0498Mark03, checkedPart2Row0498Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0498

theorem checkedPart2Row0499Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0499 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0499 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0499Mark00]; decide +kernel

theorem checkedPart2Row0499Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0499 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0499 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0499Mark01]; decide +kernel

theorem checkedPart2Row0499Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0499 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0499 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0499Mark02]; decide +kernel

theorem checkedPart2Row0499Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0499 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0499 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0499Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0499 : indexedFinalGate seedPart2Row0499 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0499) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0499Mark00, checkedPart2Row0499Mark01, checkedPart2Row0499Mark02, checkedPart2Row0499Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0499

theorem checkedPart2Row0500Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0500 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0500 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0500Mark00]; decide +kernel

theorem checkedPart2Row0500Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0500 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0500 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0500Mark01]; decide +kernel

theorem checkedPart2Row0500Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0500 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0500 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0500Mark02]; decide +kernel

theorem checkedPart2Row0500Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0500 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0500 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0500Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0500 : indexedFinalGate seedPart2Row0500 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0500) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0500Mark00, checkedPart2Row0500Mark01, checkedPart2Row0500Mark02, checkedPart2Row0500Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0500

theorem checkedPart2Row0501Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0501 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0501 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0501Mark00]; decide +kernel

theorem checkedPart2Row0501Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0501 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0501 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0501Mark01]; decide +kernel

theorem checkedPart2Row0501Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0501 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0501 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0501Mark02]; decide +kernel

theorem checkedPart2Row0501Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0501 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0501 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0501Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0501 : indexedFinalGate seedPart2Row0501 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0501) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0501Mark00, checkedPart2Row0501Mark01, checkedPart2Row0501Mark02, checkedPart2Row0501Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0501

theorem checkedPart2Row0502Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0502 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0502 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0502Mark00]; decide +kernel

theorem checkedPart2Row0502Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0502 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0502 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0502Mark01]; decide +kernel

theorem checkedPart2Row0502Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0502 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0502 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0502Mark02]; decide +kernel

theorem checkedPart2Row0502Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0502 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0502 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0502Mark03]; decide +kernel

theorem checkedPart2Row0502Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0502 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0502 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0502Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0502 : indexedFinalGate seedPart2Row0502 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0502) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0502Mark00, checkedPart2Row0502Mark01, checkedPart2Row0502Mark02, checkedPart2Row0502Mark03, checkedPart2Row0502Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0502

theorem checkedPart2Row0503Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0503 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0503 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0503Mark00]; decide +kernel

theorem checkedPart2Row0503Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0503 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0503 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0503Mark01]; decide +kernel

theorem checkedPart2Row0503Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0503 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0503 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0503Mark02]; decide +kernel

theorem checkedPart2Row0503Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0503 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0503 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0503Mark03]; decide +kernel

theorem checkedPart2Row0503Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0503 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0503 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0503Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0503 : indexedFinalGate seedPart2Row0503 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0503) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0503Mark00, checkedPart2Row0503Mark01, checkedPart2Row0503Mark02, checkedPart2Row0503Mark03, checkedPart2Row0503Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0503

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
