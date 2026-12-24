module

public import FiniteTopologyThirteenSingle327Residual1458To1466Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1458Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1458 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1458 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1458Mark00]
  decide +kernel

theorem checkedPart2Row1458Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1458 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1458 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1458Mark01]
  decide +kernel

theorem checkedPart2Row1458Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1458 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1458 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1458Mark02]
  decide +kernel

theorem checkedPart2Row1458Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1458 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1458 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1458Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1458 : indexedFinalGate seedPart2Row1458 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1458) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1458Mark00, checkedPart2Row1458Mark01, checkedPart2Row1458Mark02, checkedPart2Row1458Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1458

theorem checkedPart2Row1459Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1459 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1459 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1459Mark00]
  decide +kernel

theorem checkedPart2Row1459Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1459 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1459 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1459Mark01]
  decide +kernel

theorem checkedPart2Row1459Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1459 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1459 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1459Mark02]
  decide +kernel

theorem checkedPart2Row1459Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1459 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1459 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1459Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1459 : indexedFinalGate seedPart2Row1459 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1459) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1459Mark00, checkedPart2Row1459Mark01, checkedPart2Row1459Mark02, checkedPart2Row1459Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1459

theorem checkedPart2Row1460Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1460 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1460 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1460Mark00]
  decide +kernel

theorem checkedPart2Row1460Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1460 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1460 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1460Mark01]
  decide +kernel

theorem checkedPart2Row1460Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1460 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1460 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1460Mark02]
  decide +kernel

theorem checkedPart2Row1460Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1460 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1460 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1460Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1460 : indexedFinalGate seedPart2Row1460 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1460) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1460Mark00, checkedPart2Row1460Mark01, checkedPart2Row1460Mark02, checkedPart2Row1460Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1460

theorem checkedPart2Row1461Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1461 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1461 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1461Mark00]
  decide +kernel

theorem checkedPart2Row1461Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1461 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1461 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1461Mark01]
  decide +kernel

theorem checkedPart2Row1461Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1461 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1461 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1461Mark02]
  decide +kernel

theorem checkedPart2Row1461Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1461 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1461 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1461Mark03]
  decide +kernel

theorem checkedPart2Row1461Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1461 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1461 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1461Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1461 : indexedFinalGate seedPart2Row1461 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1461) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1461Mark00, checkedPart2Row1461Mark01, checkedPart2Row1461Mark02, checkedPart2Row1461Mark03, checkedPart2Row1461Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1461

theorem checkedPart2Row1462Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1462 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1462 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1462Mark00]
  decide +kernel

theorem checkedPart2Row1462Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1462 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1462 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1462Mark01]
  decide +kernel

theorem checkedPart2Row1462Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1462 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1462 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1462Mark02]
  decide +kernel

theorem checkedPart2Row1462Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1462 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1462 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1462Mark03]
  decide +kernel

theorem checkedPart2Row1462Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1462 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1462 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1462Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1462 : indexedFinalGate seedPart2Row1462 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1462) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1462Mark00, checkedPart2Row1462Mark01, checkedPart2Row1462Mark02, checkedPart2Row1462Mark03, checkedPart2Row1462Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1462

theorem checkedPart2Row1463Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1463 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1463 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1463Mark00]
  decide +kernel

theorem checkedPart2Row1463Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1463 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1463 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1463Mark01]
  decide +kernel

theorem checkedPart2Row1463Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1463 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1463 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1463Mark02]
  decide +kernel

theorem checkedPart2Row1463Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1463 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1463 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1463Mark03]
  decide +kernel

theorem checkedPart2Row1463Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1463 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1463 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1463Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1463 : indexedFinalGate seedPart2Row1463 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1463) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1463Mark00, checkedPart2Row1463Mark01, checkedPart2Row1463Mark02, checkedPart2Row1463Mark03, checkedPart2Row1463Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1463

theorem checkedPart2Row1464Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1464 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1464 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1464Mark00]
  decide +kernel

theorem checkedPart2Row1464Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1464 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1464 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1464Mark01]
  decide +kernel

theorem checkedPart2Row1464Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1464 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1464 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1464Mark02]
  decide +kernel

theorem checkedPart2Row1464Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1464 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1464 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1464Mark03]
  decide +kernel

theorem checkedPart2Row1464Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1464 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1464 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1464Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1464 : indexedFinalGate seedPart2Row1464 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1464) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1464Mark00, checkedPart2Row1464Mark01, checkedPart2Row1464Mark02, checkedPart2Row1464Mark03, checkedPart2Row1464Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1464

theorem checkedPart2Row1465Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1465 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1465 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1465Mark00]
  decide +kernel

theorem checkedPart2Row1465Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1465 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1465 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1465Mark01]
  decide +kernel

theorem checkedPart2Row1465Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1465 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1465 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1465Mark02]
  decide +kernel

theorem checkedPart2Row1465Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1465 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1465 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1465Mark03]
  decide +kernel

theorem checkedPart2Row1465Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1465 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1465 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1465Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1465 : indexedFinalGate seedPart2Row1465 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1465) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1465Mark00, checkedPart2Row1465Mark01, checkedPart2Row1465Mark02, checkedPart2Row1465Mark03, checkedPart2Row1465Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1465

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
