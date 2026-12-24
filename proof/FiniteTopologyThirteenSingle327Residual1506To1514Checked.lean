module

public import FiniteTopologyThirteenSingle327Residual1506To1514Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1506Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1506 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1506 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1506Mark00]
  decide +kernel

theorem checkedPart2Row1506Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1506 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1506 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1506Mark01]
  decide +kernel

theorem checkedPart2Row1506Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1506 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1506 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1506Mark02]
  decide +kernel

theorem checkedPart2Row1506Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1506 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1506 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1506Mark03]
  decide +kernel

theorem checkedPart2Row1506Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1506 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1506 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1506Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1506 : indexedFinalGate seedPart2Row1506 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1506) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1506Mark00, checkedPart2Row1506Mark01, checkedPart2Row1506Mark02, checkedPart2Row1506Mark03, checkedPart2Row1506Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1506

theorem checkedPart2Row1507Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1507 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1507 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1507Mark00]
  decide +kernel

theorem checkedPart2Row1507Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1507 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1507 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1507Mark01]
  decide +kernel

theorem checkedPart2Row1507Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1507 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1507 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1507Mark02]
  decide +kernel

theorem checkedPart2Row1507Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1507 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1507 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1507Mark03]
  decide +kernel

theorem checkedPart2Row1507Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1507 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1507 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1507Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1507 : indexedFinalGate seedPart2Row1507 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1507) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1507Mark00, checkedPart2Row1507Mark01, checkedPart2Row1507Mark02, checkedPart2Row1507Mark03, checkedPart2Row1507Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1507

theorem checkedPart2Row1508Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1508 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1508 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1508Mark00]
  decide +kernel

theorem checkedPart2Row1508Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1508 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1508 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1508Mark01]
  decide +kernel

theorem checkedPart2Row1508Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1508 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1508 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1508Mark02]
  decide +kernel

theorem checkedPart2Row1508Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1508 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1508 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1508Mark03]
  decide +kernel

theorem checkedPart2Row1508Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1508 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1508 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1508Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1508 : indexedFinalGate seedPart2Row1508 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1508) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1508Mark00, checkedPart2Row1508Mark01, checkedPart2Row1508Mark02, checkedPart2Row1508Mark03, checkedPart2Row1508Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1508

theorem checkedPart2Row1509Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1509 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1509 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1509Mark00]
  decide +kernel

theorem checkedPart2Row1509Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1509 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1509 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1509Mark01]
  decide +kernel

theorem checkedPart2Row1509Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1509 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1509 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1509Mark02]
  decide +kernel

theorem checkedPart2Row1509Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1509 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1509 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1509Mark03]
  decide +kernel

theorem checkedPart2Row1509Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1509 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1509 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1509Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1509 : indexedFinalGate seedPart2Row1509 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1509) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1509Mark00, checkedPart2Row1509Mark01, checkedPart2Row1509Mark02, checkedPart2Row1509Mark03, checkedPart2Row1509Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1509

theorem checkedPart2Row1510Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1510 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1510 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1510Mark00]
  decide +kernel

theorem checkedPart2Row1510Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1510 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1510 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1510Mark01]
  decide +kernel

theorem checkedPart2Row1510Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1510 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1510 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1510Mark02]
  decide +kernel

theorem checkedPart2Row1510Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1510 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1510 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1510Mark03]
  decide +kernel

theorem checkedPart2Row1510Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1510 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1510 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1510Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1510 : indexedFinalGate seedPart2Row1510 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1510) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1510Mark00, checkedPart2Row1510Mark01, checkedPart2Row1510Mark02, checkedPart2Row1510Mark03, checkedPart2Row1510Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1510

theorem checkedPart2Row1511Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1511 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1511 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1511Mark00]
  decide +kernel

theorem checkedPart2Row1511Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1511 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1511 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1511Mark01]
  decide +kernel

theorem checkedPart2Row1511Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1511 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1511 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1511Mark02]
  decide +kernel

theorem checkedPart2Row1511Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1511 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1511 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1511Mark03]
  decide +kernel

theorem checkedPart2Row1511Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1511 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1511 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1511Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1511 : indexedFinalGate seedPart2Row1511 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1511) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1511Mark00, checkedPart2Row1511Mark01, checkedPart2Row1511Mark02, checkedPart2Row1511Mark03, checkedPart2Row1511Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1511

theorem checkedPart2Row1512Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1512 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1512 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1512Mark00]
  decide +kernel

theorem checkedPart2Row1512Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1512 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1512 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1512Mark01]
  decide +kernel

theorem checkedPart2Row1512Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1512 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1512 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1512Mark02]
  decide +kernel

theorem checkedPart2Row1512Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1512 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1512 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1512Mark03]
  decide +kernel

theorem checkedPart2Row1512Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1512 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1512 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1512Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1512 : indexedFinalGate seedPart2Row1512 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1512) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1512Mark00, checkedPart2Row1512Mark01, checkedPart2Row1512Mark02, checkedPart2Row1512Mark03, checkedPart2Row1512Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1512

theorem checkedPart2Row1513Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1513 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1513 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1513Mark00]
  decide +kernel

theorem checkedPart2Row1513Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1513 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1513 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1513Mark01]
  decide +kernel

theorem checkedPart2Row1513Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1513 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1513 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1513Mark02]
  decide +kernel

theorem checkedPart2Row1513Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1513 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1513 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1513Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1513 : indexedFinalGate seedPart2Row1513 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1513) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1513Mark00, checkedPart2Row1513Mark01, checkedPart2Row1513Mark02, checkedPart2Row1513Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1513

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
