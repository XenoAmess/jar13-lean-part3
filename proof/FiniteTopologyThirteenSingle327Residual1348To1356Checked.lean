module

public import FiniteTopologyThirteenSingle327Residual1348To1356Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1348Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1348 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1348 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1348Mark00]
  decide +kernel

theorem checkedPart2Row1348Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1348 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1348 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1348Mark01]
  decide +kernel

theorem checkedPart2Row1348Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1348 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1348 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1348Mark02]
  decide +kernel

theorem checkedPart2Row1348Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1348 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1348 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1348Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1348 : indexedFinalGate seedPart2Row1348 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1348) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1348Mark00, checkedPart2Row1348Mark01, checkedPart2Row1348Mark02, checkedPart2Row1348Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1348

theorem checkedPart2Row1349Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1349 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1349 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1349Mark00]
  decide +kernel

theorem checkedPart2Row1349Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1349 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1349 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1349Mark01]
  decide +kernel

theorem checkedPart2Row1349Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1349 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1349 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1349Mark02]
  decide +kernel

theorem checkedPart2Row1349Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1349 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1349 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1349Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1349 : indexedFinalGate seedPart2Row1349 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1349) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1349Mark00, checkedPart2Row1349Mark01, checkedPart2Row1349Mark02, checkedPart2Row1349Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1349

theorem checkedPart2Row1350Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1350 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1350 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1350Mark00]
  decide +kernel

theorem checkedPart2Row1350Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1350 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1350 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1350Mark01]
  decide +kernel

theorem checkedPart2Row1350Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1350 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1350 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1350Mark02]
  decide +kernel

theorem checkedPart2Row1350Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1350 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1350 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1350Mark03]
  decide +kernel

theorem checkedPart2Row1350Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1350 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1350 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1350Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1350 : indexedFinalGate seedPart2Row1350 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1350) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1350Mark00, checkedPart2Row1350Mark01, checkedPart2Row1350Mark02, checkedPart2Row1350Mark03, checkedPart2Row1350Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1350

theorem checkedPart2Row1351Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1351 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1351 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1351Mark00]
  decide +kernel

theorem checkedPart2Row1351Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1351 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1351 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1351Mark01]
  decide +kernel

theorem checkedPart2Row1351Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1351 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1351 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1351Mark02]
  decide +kernel

theorem checkedPart2Row1351Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1351 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1351 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1351Mark03]
  decide +kernel

theorem checkedPart2Row1351Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1351 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1351 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1351Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1351 : indexedFinalGate seedPart2Row1351 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1351) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1351Mark00, checkedPart2Row1351Mark01, checkedPart2Row1351Mark02, checkedPart2Row1351Mark03, checkedPart2Row1351Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1351

theorem checkedPart2Row1352Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1352 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1352 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1352Mark00]
  decide +kernel

theorem checkedPart2Row1352Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1352 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1352 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1352Mark01]
  decide +kernel

theorem checkedPart2Row1352Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1352 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1352 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1352Mark02]
  decide +kernel

theorem checkedPart2Row1352Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1352 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1352 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1352Mark03]
  decide +kernel

theorem checkedPart2Row1352Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1352 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1352 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1352Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1352 : indexedFinalGate seedPart2Row1352 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1352) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1352Mark00, checkedPart2Row1352Mark01, checkedPart2Row1352Mark02, checkedPart2Row1352Mark03, checkedPart2Row1352Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1352

theorem checkedPart2Row1353Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1353 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1353 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1353Mark00]
  decide +kernel

theorem checkedPart2Row1353Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1353 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1353 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1353Mark01]
  decide +kernel

theorem checkedPart2Row1353Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1353 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1353 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1353Mark02]
  decide +kernel

theorem checkedPart2Row1353Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1353 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1353 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1353Mark03]
  decide +kernel

theorem checkedPart2Row1353Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1353 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1353 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1353Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1353 : indexedFinalGate seedPart2Row1353 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1353) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1353Mark00, checkedPart2Row1353Mark01, checkedPart2Row1353Mark02, checkedPart2Row1353Mark03, checkedPart2Row1353Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1353

theorem checkedPart2Row1354Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1354 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1354 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1354Mark00]
  decide +kernel

theorem checkedPart2Row1354Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1354 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1354 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1354Mark01]
  decide +kernel

theorem checkedPart2Row1354Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1354 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1354 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1354Mark02]
  decide +kernel

theorem checkedPart2Row1354Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1354 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1354 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1354Mark03]
  decide +kernel

theorem checkedPart2Row1354Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1354 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1354 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1354Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1354 : indexedFinalGate seedPart2Row1354 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1354) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1354Mark00, checkedPart2Row1354Mark01, checkedPart2Row1354Mark02, checkedPart2Row1354Mark03, checkedPart2Row1354Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1354

theorem checkedPart2Row1355Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1355 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1355 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1355Mark00]
  decide +kernel

theorem checkedPart2Row1355Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1355 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1355 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1355Mark01]
  decide +kernel

theorem checkedPart2Row1355Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1355 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1355 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1355Mark02]
  decide +kernel

theorem checkedPart2Row1355Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1355 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1355 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1355Mark03]
  decide +kernel

theorem checkedPart2Row1355Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1355 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1355 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1355Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1355 : indexedFinalGate seedPart2Row1355 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1355) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1355Mark00, checkedPart2Row1355Mark01, checkedPart2Row1355Mark02, checkedPart2Row1355Mark03, checkedPart2Row1355Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1355

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
