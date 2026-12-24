module

public import FiniteTopologyThirteenSingle327Residual1482To1490Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1482Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1482 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1482 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1482Mark00]
  decide +kernel

theorem checkedPart2Row1482Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1482 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1482 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1482Mark01]
  decide +kernel

theorem checkedPart2Row1482Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1482 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1482 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1482Mark02]
  decide +kernel

theorem checkedPart2Row1482Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1482 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1482 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1482Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1482 : indexedFinalGate seedPart2Row1482 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1482) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1482Mark00, checkedPart2Row1482Mark01, checkedPart2Row1482Mark02, checkedPart2Row1482Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1482

theorem checkedPart2Row1483Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1483 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1483 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1483Mark00]
  decide +kernel

theorem checkedPart2Row1483Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1483 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1483 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1483Mark01]
  decide +kernel

theorem checkedPart2Row1483Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1483 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1483 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1483Mark02]
  decide +kernel

theorem checkedPart2Row1483Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1483 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1483 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1483Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1483 : indexedFinalGate seedPart2Row1483 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1483) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1483Mark00, checkedPart2Row1483Mark01, checkedPart2Row1483Mark02, checkedPart2Row1483Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1483

theorem checkedPart2Row1484Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1484 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1484 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1484Mark00]
  decide +kernel

theorem checkedPart2Row1484Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1484 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1484 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1484Mark01]
  decide +kernel

theorem checkedPart2Row1484Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1484 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1484 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1484Mark02]
  decide +kernel

theorem checkedPart2Row1484Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1484 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1484 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1484Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1484 : indexedFinalGate seedPart2Row1484 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1484) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1484Mark00, checkedPart2Row1484Mark01, checkedPart2Row1484Mark02, checkedPart2Row1484Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1484

theorem checkedPart2Row1485Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1485 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1485 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1485Mark00]
  decide +kernel

theorem checkedPart2Row1485Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1485 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1485 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1485Mark01]
  decide +kernel

theorem checkedPart2Row1485Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1485 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1485 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1485Mark02]
  decide +kernel

theorem checkedPart2Row1485Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1485 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1485 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1485Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1485 : indexedFinalGate seedPart2Row1485 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1485) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1485Mark00, checkedPart2Row1485Mark01, checkedPart2Row1485Mark02, checkedPart2Row1485Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1485

theorem checkedPart2Row1486Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1486 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1486 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1486Mark00]
  decide +kernel

theorem checkedPart2Row1486Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1486 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1486 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1486Mark01]
  decide +kernel

theorem checkedPart2Row1486Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1486 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1486 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1486Mark02]
  decide +kernel

theorem checkedPart2Row1486Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1486 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1486 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1486Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1486 : indexedFinalGate seedPart2Row1486 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1486) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1486Mark00, checkedPart2Row1486Mark01, checkedPart2Row1486Mark02, checkedPart2Row1486Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1486

theorem checkedPart2Row1487Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1487 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1487 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1487Mark00]
  decide +kernel

theorem checkedPart2Row1487Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1487 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1487 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1487Mark01]
  decide +kernel

theorem checkedPart2Row1487Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1487 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1487 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1487Mark02]
  decide +kernel

theorem checkedPart2Row1487Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1487 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1487 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1487Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1487 : indexedFinalGate seedPart2Row1487 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1487) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1487Mark00, checkedPart2Row1487Mark01, checkedPart2Row1487Mark02, checkedPart2Row1487Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1487

theorem checkedPart2Row1488Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1488 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1488 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1488Mark00]
  decide +kernel

theorem checkedPart2Row1488Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1488 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1488 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1488Mark01]
  decide +kernel

theorem checkedPart2Row1488Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1488 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1488 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1488Mark02]
  decide +kernel

theorem checkedPart2Row1488Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1488 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1488 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1488Mark03]
  decide +kernel

theorem checkedPart2Row1488Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1488 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1488 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1488Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1488 : indexedFinalGate seedPart2Row1488 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1488) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1488Mark00, checkedPart2Row1488Mark01, checkedPart2Row1488Mark02, checkedPart2Row1488Mark03, checkedPart2Row1488Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1488

theorem checkedPart2Row1489Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1489 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1489 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1489Mark00]
  decide +kernel

theorem checkedPart2Row1489Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1489 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1489 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1489Mark01]
  decide +kernel

theorem checkedPart2Row1489Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1489 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1489 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1489Mark02]
  decide +kernel

theorem checkedPart2Row1489Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1489 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1489 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1489Mark03]
  decide +kernel

theorem checkedPart2Row1489Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1489 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1489 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1489Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1489 : indexedFinalGate seedPart2Row1489 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1489) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1489Mark00, checkedPart2Row1489Mark01, checkedPart2Row1489Mark02, checkedPart2Row1489Mark03, checkedPart2Row1489Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1489

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
