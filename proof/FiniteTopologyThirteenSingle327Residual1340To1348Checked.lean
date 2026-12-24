module

public import FiniteTopologyThirteenSingle327Residual1340To1348Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1340Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1340 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1340 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1340Mark00]
  decide +kernel

theorem checkedPart2Row1340Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1340 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1340 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1340Mark01]
  decide +kernel

theorem checkedPart2Row1340Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1340 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1340 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1340Mark02]
  decide +kernel

theorem checkedPart2Row1340Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1340 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1340 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1340Mark03]
  decide +kernel

theorem checkedPart2Row1340Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1340 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1340 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1340Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1340 : indexedFinalGate seedPart2Row1340 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1340) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1340Mark00, checkedPart2Row1340Mark01, checkedPart2Row1340Mark02, checkedPart2Row1340Mark03, checkedPart2Row1340Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1340

theorem checkedPart2Row1341Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1341 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1341 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1341Mark00]
  decide +kernel

theorem checkedPart2Row1341Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1341 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1341 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1341Mark01]
  decide +kernel

theorem checkedPart2Row1341Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1341 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1341 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1341Mark02]
  decide +kernel

theorem checkedPart2Row1341Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1341 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1341 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1341Mark03]
  decide +kernel

theorem checkedPart2Row1341Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1341 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1341 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1341Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1341 : indexedFinalGate seedPart2Row1341 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1341) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1341Mark00, checkedPart2Row1341Mark01, checkedPart2Row1341Mark02, checkedPart2Row1341Mark03, checkedPart2Row1341Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1341

theorem checkedPart2Row1342Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1342 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1342 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1342Mark00]
  decide +kernel

theorem checkedPart2Row1342Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1342 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1342 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1342Mark01]
  decide +kernel

theorem checkedPart2Row1342Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1342 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1342 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1342Mark02]
  decide +kernel

theorem checkedPart2Row1342Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1342 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1342 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1342Mark03]
  decide +kernel

theorem checkedPart2Row1342Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1342 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1342 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1342Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1342 : indexedFinalGate seedPart2Row1342 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1342) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1342Mark00, checkedPart2Row1342Mark01, checkedPart2Row1342Mark02, checkedPart2Row1342Mark03, checkedPart2Row1342Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1342

theorem checkedPart2Row1343Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1343 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1343 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1343Mark00]
  decide +kernel

theorem checkedPart2Row1343Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1343 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1343 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1343Mark01]
  decide +kernel

theorem checkedPart2Row1343Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1343 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1343 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1343Mark02]
  decide +kernel

theorem checkedPart2Row1343Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1343 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1343 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1343Mark03]
  decide +kernel

theorem checkedPart2Row1343Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1343 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1343 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1343Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1343 : indexedFinalGate seedPart2Row1343 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1343) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1343Mark00, checkedPart2Row1343Mark01, checkedPart2Row1343Mark02, checkedPart2Row1343Mark03, checkedPart2Row1343Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1343

theorem checkedPart2Row1344Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1344 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1344 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1344Mark00]
  decide +kernel

theorem checkedPart2Row1344Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1344 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1344 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1344Mark01]
  decide +kernel

theorem checkedPart2Row1344Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1344 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1344 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1344Mark02]
  decide +kernel

theorem checkedPart2Row1344Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1344 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1344 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1344Mark03]
  decide +kernel

theorem checkedPart2Row1344Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1344 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1344 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1344Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1344 : indexedFinalGate seedPart2Row1344 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1344) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1344Mark00, checkedPart2Row1344Mark01, checkedPart2Row1344Mark02, checkedPart2Row1344Mark03, checkedPart2Row1344Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1344

theorem checkedPart2Row1345Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1345 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1345 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1345Mark00]
  decide +kernel

theorem checkedPart2Row1345Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1345 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1345 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1345Mark01]
  decide +kernel

theorem checkedPart2Row1345Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1345 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1345 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1345Mark02]
  decide +kernel

theorem checkedPart2Row1345Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1345 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1345 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1345Mark03]
  decide +kernel

theorem checkedPart2Row1345Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1345 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1345 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1345Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1345 : indexedFinalGate seedPart2Row1345 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1345) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1345Mark00, checkedPart2Row1345Mark01, checkedPart2Row1345Mark02, checkedPart2Row1345Mark03, checkedPart2Row1345Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1345

theorem checkedPart2Row1346Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1346 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1346 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1346Mark00]
  decide +kernel

theorem checkedPart2Row1346Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1346 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1346 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1346Mark01]
  decide +kernel

theorem checkedPart2Row1346Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1346 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1346 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1346Mark02]
  decide +kernel

theorem checkedPart2Row1346Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1346 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1346 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1346Mark03]
  decide +kernel

theorem checkedPart2Row1346Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1346 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1346 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1346Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1346 : indexedFinalGate seedPart2Row1346 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1346) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1346Mark00, checkedPart2Row1346Mark01, checkedPart2Row1346Mark02, checkedPart2Row1346Mark03, checkedPart2Row1346Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1346

theorem checkedPart2Row1347Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1347 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1347 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1347Mark00]
  decide +kernel

theorem checkedPart2Row1347Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1347 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1347 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1347Mark01]
  decide +kernel

theorem checkedPart2Row1347Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1347 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1347 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1347Mark02]
  decide +kernel

theorem checkedPart2Row1347Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1347 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1347 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1347Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1347 : indexedFinalGate seedPart2Row1347 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1347) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1347Mark00, checkedPart2Row1347Mark01, checkedPart2Row1347Mark02, checkedPart2Row1347Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1347

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
