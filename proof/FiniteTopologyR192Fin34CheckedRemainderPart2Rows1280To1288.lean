module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1280To1288
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1280Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1280 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1280 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1280Mark00]; decide +kernel

theorem checkedPart2Row1280Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1280 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1280 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1280Mark01]; decide +kernel

theorem checkedPart2Row1280Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1280 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1280 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1280Mark02]; decide +kernel

theorem checkedPart2Row1280Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1280 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1280 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1280Mark03]; decide +kernel

theorem checkedPart2Row1280Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1280 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1280 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1280Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1280 : indexedFinalGate seedPart2Row1280 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1280) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1280Mark00, checkedPart2Row1280Mark01, checkedPart2Row1280Mark02, checkedPart2Row1280Mark03, checkedPart2Row1280Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1280

theorem checkedPart2Row1281Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1281 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1281 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1281Mark00]; decide +kernel

theorem checkedPart2Row1281Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1281 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1281 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1281Mark01]; decide +kernel

theorem checkedPart2Row1281Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1281 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1281 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1281Mark02]; decide +kernel

theorem checkedPart2Row1281Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1281 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1281 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1281Mark03]; decide +kernel

theorem checkedPart2Row1281Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1281 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1281 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1281Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1281 : indexedFinalGate seedPart2Row1281 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1281) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1281Mark00, checkedPart2Row1281Mark01, checkedPart2Row1281Mark02, checkedPart2Row1281Mark03, checkedPart2Row1281Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1281

theorem checkedPart2Row1282Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1282 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1282 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1282Mark00]; decide +kernel

theorem checkedPart2Row1282Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1282 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1282 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1282Mark01]; decide +kernel

theorem checkedPart2Row1282Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1282 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1282 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1282Mark02]; decide +kernel

theorem checkedPart2Row1282Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1282 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1282 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1282Mark03]; decide +kernel

theorem checkedPart2Row1282Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1282 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1282 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1282Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1282 : indexedFinalGate seedPart2Row1282 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1282) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1282Mark00, checkedPart2Row1282Mark01, checkedPart2Row1282Mark02, checkedPart2Row1282Mark03, checkedPart2Row1282Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1282

theorem checkedPart2Row1283Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1283 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1283 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1283Mark00]; decide +kernel

theorem checkedPart2Row1283Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1283 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1283 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1283Mark01]; decide +kernel

theorem checkedPart2Row1283Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1283 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1283 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1283Mark02]; decide +kernel

theorem checkedPart2Row1283Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1283 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1283 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1283Mark03]; decide +kernel

theorem checkedPart2Row1283Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1283 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1283 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1283Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1283 : indexedFinalGate seedPart2Row1283 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1283) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1283Mark00, checkedPart2Row1283Mark01, checkedPart2Row1283Mark02, checkedPart2Row1283Mark03, checkedPart2Row1283Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1283

theorem checkedPart2Row1284Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1284 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1284 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1284Mark00]; decide +kernel

theorem checkedPart2Row1284Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1284 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1284 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1284Mark01]; decide +kernel

theorem checkedPart2Row1284Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1284 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1284 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1284Mark02]; decide +kernel

theorem checkedPart2Row1284Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1284 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1284 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1284Mark03]; decide +kernel

theorem checkedPart2Row1284Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1284 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1284 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1284Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1284 : indexedFinalGate seedPart2Row1284 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1284) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1284Mark00, checkedPart2Row1284Mark01, checkedPart2Row1284Mark02, checkedPart2Row1284Mark03, checkedPart2Row1284Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1284

theorem checkedPart2Row1285Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1285 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1285 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1285Mark01]; decide +kernel

theorem checkedPart2Row1285Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1285 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1285 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1285Mark02]; decide +kernel

theorem checkedPart2Row1285Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1285 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1285 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1285Mark03]; decide +kernel

theorem checkedPart2Row1285Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1285 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1285 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1285Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1285 : indexedFinalGate seedPart2Row1285 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1285) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1285Mark01, checkedPart2Row1285Mark02, checkedPart2Row1285Mark03, checkedPart2Row1285Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1285

theorem checkedPart2Row1286Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1286 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1286 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1286Mark00]; decide +kernel

theorem checkedPart2Row1286Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1286 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1286 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1286Mark01]; decide +kernel

theorem checkedPart2Row1286Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1286 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1286 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1286Mark02]; decide +kernel

theorem checkedPart2Row1286Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1286 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1286 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1286Mark03]; decide +kernel

theorem checkedPart2Row1286Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1286 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1286 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1286Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1286 : indexedFinalGate seedPart2Row1286 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1286) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1286Mark00, checkedPart2Row1286Mark01, checkedPart2Row1286Mark02, checkedPart2Row1286Mark03, checkedPart2Row1286Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1286

theorem checkedPart2Row1287Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1287 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1287 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1287Mark00]; decide +kernel

theorem checkedPart2Row1287Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1287 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1287 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1287Mark01]; decide +kernel

theorem checkedPart2Row1287Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1287 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1287 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1287Mark02]; decide +kernel

theorem checkedPart2Row1287Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1287 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1287 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1287Mark03]; decide +kernel

theorem checkedPart2Row1287Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1287 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1287 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1287Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1287 : indexedFinalGate seedPart2Row1287 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1287) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1287Mark00, checkedPart2Row1287Mark01, checkedPart2Row1287Mark02, checkedPart2Row1287Mark03, checkedPart2Row1287Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1287

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
