module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1272To1280
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1272Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1272 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1272 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1272Mark00]; decide +kernel

theorem checkedPart2Row1272Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1272 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1272 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1272Mark01]; decide +kernel

theorem checkedPart2Row1272Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1272 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1272 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1272Mark02]; decide +kernel

theorem checkedPart2Row1272Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1272 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1272 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1272Mark03]; decide +kernel

theorem checkedPart2Row1272Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1272 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1272 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1272Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1272 : indexedFinalGate seedPart2Row1272 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1272) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1272Mark00, checkedPart2Row1272Mark01, checkedPart2Row1272Mark02, checkedPart2Row1272Mark03, checkedPart2Row1272Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1272

theorem checkedPart2Row1273Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1273 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1273 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1273Mark00]; decide +kernel

theorem checkedPart2Row1273Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1273 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1273 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1273Mark01]; decide +kernel

theorem checkedPart2Row1273Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1273 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1273 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1273Mark02]; decide +kernel

theorem checkedPart2Row1273Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1273 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1273 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1273Mark03]; decide +kernel

theorem checkedPart2Row1273Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1273 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1273 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1273Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1273 : indexedFinalGate seedPart2Row1273 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1273) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1273Mark00, checkedPart2Row1273Mark01, checkedPart2Row1273Mark02, checkedPart2Row1273Mark03, checkedPart2Row1273Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1273

theorem checkedPart2Row1274Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1274 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1274 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1274Mark00]; decide +kernel

theorem checkedPart2Row1274Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1274 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1274 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1274Mark01]; decide +kernel

theorem checkedPart2Row1274Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1274 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1274 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1274Mark02]; decide +kernel

theorem checkedPart2Row1274Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1274 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1274 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1274Mark03]; decide +kernel

theorem checkedPart2Row1274Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1274 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1274 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1274Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1274 : indexedFinalGate seedPart2Row1274 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1274) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1274Mark00, checkedPart2Row1274Mark01, checkedPart2Row1274Mark02, checkedPart2Row1274Mark03, checkedPart2Row1274Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1274

theorem checkedPart2Row1275Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1275 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1275 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1275Mark00]; decide +kernel

theorem checkedPart2Row1275Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1275 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1275 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1275Mark01]; decide +kernel

theorem checkedPart2Row1275Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1275 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1275 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1275Mark02]; decide +kernel

theorem checkedPart2Row1275Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1275 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1275 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1275Mark03]; decide +kernel

theorem checkedPart2Row1275Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1275 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1275 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1275Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1275 : indexedFinalGate seedPart2Row1275 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1275) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1275Mark00, checkedPart2Row1275Mark01, checkedPart2Row1275Mark02, checkedPart2Row1275Mark03, checkedPart2Row1275Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1275

theorem checkedPart2Row1276Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1276 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1276 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1276Mark00]; decide +kernel

theorem checkedPart2Row1276Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1276 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1276 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1276Mark01]; decide +kernel

theorem checkedPart2Row1276Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1276 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1276 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1276Mark02]; decide +kernel

theorem checkedPart2Row1276Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1276 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1276 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1276Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1276 : indexedFinalGate seedPart2Row1276 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1276) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1276Mark00, checkedPart2Row1276Mark01, checkedPart2Row1276Mark02, checkedPart2Row1276Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1276

theorem checkedPart2Row1277Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1277 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1277 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1277Mark00]; decide +kernel

theorem checkedPart2Row1277Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1277 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1277 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1277Mark01]; decide +kernel

theorem checkedPart2Row1277Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1277 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1277 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1277Mark02]; decide +kernel

theorem checkedPart2Row1277Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1277 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1277 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1277Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1277 : indexedFinalGate seedPart2Row1277 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1277) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1277Mark00, checkedPart2Row1277Mark01, checkedPart2Row1277Mark02, checkedPart2Row1277Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1277

theorem checkedPart2Row1278Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1278 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1278 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1278Mark00]; decide +kernel

theorem checkedPart2Row1278Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1278 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1278 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1278Mark01]; decide +kernel

theorem checkedPart2Row1278Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1278 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1278 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1278Mark02]; decide +kernel

theorem checkedPart2Row1278Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1278 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1278 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1278Mark03]; decide +kernel

theorem checkedPart2Row1278Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1278 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1278 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1278Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1278 : indexedFinalGate seedPart2Row1278 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1278) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1278Mark00, checkedPart2Row1278Mark01, checkedPart2Row1278Mark02, checkedPart2Row1278Mark03, checkedPart2Row1278Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1278

theorem checkedPart2Row1279Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1279 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1279 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1279Mark00]; decide +kernel

theorem checkedPart2Row1279Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1279 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1279 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1279Mark01]; decide +kernel

theorem checkedPart2Row1279Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1279 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1279 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1279Mark02]; decide +kernel

theorem checkedPart2Row1279Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1279 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1279 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1279Mark03]; decide +kernel

theorem checkedPart2Row1279Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1279 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1279 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1279Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1279 : indexedFinalGate seedPart2Row1279 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1279) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1279Mark00, checkedPart2Row1279Mark01, checkedPart2Row1279Mark02, checkedPart2Row1279Mark03, checkedPart2Row1279Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1279

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
