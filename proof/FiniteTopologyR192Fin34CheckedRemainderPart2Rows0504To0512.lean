module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0504To0512
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0504Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0504 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0504 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0504Mark00]; decide +kernel

theorem checkedPart2Row0504Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0504 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0504 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0504Mark01]; decide +kernel

theorem checkedPart2Row0504Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0504 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0504 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0504Mark02]; decide +kernel

theorem checkedPart2Row0504Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0504 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0504 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0504Mark03]; decide +kernel

theorem checkedPart2Row0504Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0504 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0504 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0504Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0504 : indexedFinalGate seedPart2Row0504 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0504) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0504Mark00, checkedPart2Row0504Mark01, checkedPart2Row0504Mark02, checkedPart2Row0504Mark03, checkedPart2Row0504Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0504

theorem checkedPart2Row0505Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0505 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0505 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0505Mark00]; decide +kernel

theorem checkedPart2Row0505Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0505 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0505 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0505Mark01]; decide +kernel

theorem checkedPart2Row0505Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0505 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0505 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0505Mark02]; decide +kernel

theorem checkedPart2Row0505Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0505 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0505 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0505Mark03]; decide +kernel

theorem checkedPart2Row0505Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0505 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0505 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0505Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0505 : indexedFinalGate seedPart2Row0505 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0505) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0505Mark00, checkedPart2Row0505Mark01, checkedPart2Row0505Mark02, checkedPart2Row0505Mark03, checkedPart2Row0505Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0505

theorem checkedPart2Row0506Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0506 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0506 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0506Mark00]; decide +kernel

theorem checkedPart2Row0506Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0506 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0506 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0506Mark01]; decide +kernel

theorem checkedPart2Row0506Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0506 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0506 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0506Mark02]; decide +kernel

theorem checkedPart2Row0506Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0506 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0506 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0506Mark03]; decide +kernel

theorem checkedPart2Row0506Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0506 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0506 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0506Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0506 : indexedFinalGate seedPart2Row0506 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0506) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0506Mark00, checkedPart2Row0506Mark01, checkedPart2Row0506Mark02, checkedPart2Row0506Mark03, checkedPart2Row0506Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0506

theorem checkedPart2Row0507Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0507 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0507 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0507Mark00]; decide +kernel

theorem checkedPart2Row0507Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0507 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0507 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0507Mark01]; decide +kernel

theorem checkedPart2Row0507Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0507 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0507 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0507Mark02]; decide +kernel

theorem checkedPart2Row0507Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0507 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0507 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0507Mark03]; decide +kernel

theorem checkedPart2Row0507Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0507 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0507 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0507Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0507 : indexedFinalGate seedPart2Row0507 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0507) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0507Mark00, checkedPart2Row0507Mark01, checkedPart2Row0507Mark02, checkedPart2Row0507Mark03, checkedPart2Row0507Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0507

theorem checkedPart2Row0508Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0508 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0508 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0508Mark00]; decide +kernel

theorem checkedPart2Row0508Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0508 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0508 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0508Mark01]; decide +kernel

theorem checkedPart2Row0508Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0508 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0508 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0508Mark02]; decide +kernel

theorem checkedPart2Row0508Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0508 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0508 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0508Mark03]; decide +kernel

theorem checkedPart2Row0508Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0508 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0508 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0508Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0508 : indexedFinalGate seedPart2Row0508 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0508) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0508Mark00, checkedPart2Row0508Mark01, checkedPart2Row0508Mark02, checkedPart2Row0508Mark03, checkedPart2Row0508Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0508

theorem checkedPart2Row0509Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0509 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0509 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0509Mark00]; decide +kernel

theorem checkedPart2Row0509Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0509 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0509 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0509Mark01]; decide +kernel

theorem checkedPart2Row0509Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0509 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0509 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0509Mark02]; decide +kernel

theorem checkedPart2Row0509Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0509 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0509 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0509Mark03]; decide +kernel

theorem checkedPart2Row0509Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0509 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0509 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0509Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0509 : indexedFinalGate seedPart2Row0509 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0509) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0509Mark00, checkedPart2Row0509Mark01, checkedPart2Row0509Mark02, checkedPart2Row0509Mark03, checkedPart2Row0509Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0509

theorem checkedPart2Row0510Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0510 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0510 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0510Mark00]; decide +kernel

theorem checkedPart2Row0510Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0510 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0510 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0510Mark01]; decide +kernel

theorem checkedPart2Row0510Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0510 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0510 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0510Mark02]; decide +kernel

theorem checkedPart2Row0510Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0510 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0510 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0510Mark03]; decide +kernel

theorem checkedPart2Row0510Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0510 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0510 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0510Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0510 : indexedFinalGate seedPart2Row0510 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0510) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0510Mark00, checkedPart2Row0510Mark01, checkedPart2Row0510Mark02, checkedPart2Row0510Mark03, checkedPart2Row0510Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0510

theorem checkedPart2Row0511Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0511 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0511 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0511Mark01]; decide +kernel

theorem checkedPart2Row0511Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0511 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0511 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0511Mark02]; decide +kernel

theorem checkedPart2Row0511Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0511 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0511 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0511Mark03]; decide +kernel

theorem checkedPart2Row0511Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0511 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0511 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0511Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0511 : indexedFinalGate seedPart2Row0511 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0511) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0511Mark01, checkedPart2Row0511Mark02, checkedPart2Row0511Mark03, checkedPart2Row0511Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0511

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
