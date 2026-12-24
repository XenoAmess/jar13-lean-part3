module

public import FiniteTopologyThirteenSingle327Residual1364To1372Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1364Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1364 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1364 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1364Mark00]
  decide +kernel

theorem checkedPart2Row1364Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1364 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1364 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1364Mark01]
  decide +kernel

theorem checkedPart2Row1364Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1364 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1364 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1364Mark02]
  decide +kernel

theorem checkedPart2Row1364Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1364 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1364 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1364Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1364 : indexedFinalGate seedPart2Row1364 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1364) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1364Mark00, checkedPart2Row1364Mark01, checkedPart2Row1364Mark02, checkedPart2Row1364Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1364

theorem checkedPart2Row1365Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1365 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1365 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1365Mark00]
  decide +kernel

theorem checkedPart2Row1365Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1365 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1365 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1365Mark01]
  decide +kernel

theorem checkedPart2Row1365Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1365 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1365 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1365Mark02]
  decide +kernel

theorem checkedPart2Row1365Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1365 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1365 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1365Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1365 : indexedFinalGate seedPart2Row1365 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1365) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1365Mark00, checkedPart2Row1365Mark01, checkedPart2Row1365Mark02, checkedPart2Row1365Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1365

theorem checkedPart2Row1366Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1366 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1366 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1366Mark00]
  decide +kernel

theorem checkedPart2Row1366Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1366 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1366 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1366Mark01]
  decide +kernel

theorem checkedPart2Row1366Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1366 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1366 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1366Mark02]
  decide +kernel

theorem checkedPart2Row1366Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1366 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1366 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1366Mark03]
  decide +kernel

theorem checkedPart2Row1366Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1366 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1366 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1366Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1366 : indexedFinalGate seedPart2Row1366 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1366) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1366Mark00, checkedPart2Row1366Mark01, checkedPart2Row1366Mark02, checkedPart2Row1366Mark03, checkedPart2Row1366Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1366

theorem checkedPart2Row1367Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1367 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1367 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1367Mark00]
  decide +kernel

theorem checkedPart2Row1367Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1367 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1367 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1367Mark01]
  decide +kernel

theorem checkedPart2Row1367Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1367 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1367 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1367Mark02]
  decide +kernel

theorem checkedPart2Row1367Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1367 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1367 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1367Mark03]
  decide +kernel

theorem checkedPart2Row1367Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1367 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1367 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1367Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1367 : indexedFinalGate seedPart2Row1367 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1367) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1367Mark00, checkedPart2Row1367Mark01, checkedPart2Row1367Mark02, checkedPart2Row1367Mark03, checkedPart2Row1367Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1367

theorem checkedPart2Row1368Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1368 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1368 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1368Mark00]
  decide +kernel

theorem checkedPart2Row1368Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1368 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1368 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1368Mark01]
  decide +kernel

theorem checkedPart2Row1368Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1368 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1368 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1368Mark02]
  decide +kernel

theorem checkedPart2Row1368Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1368 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1368 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1368Mark03]
  decide +kernel

theorem checkedPart2Row1368Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1368 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1368 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1368Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1368 : indexedFinalGate seedPart2Row1368 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1368) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1368Mark00, checkedPart2Row1368Mark01, checkedPart2Row1368Mark02, checkedPart2Row1368Mark03, checkedPart2Row1368Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1368

theorem checkedPart2Row1369Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1369 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1369 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1369Mark00]
  decide +kernel

theorem checkedPart2Row1369Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1369 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1369 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1369Mark01]
  decide +kernel

theorem checkedPart2Row1369Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1369 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1369 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1369Mark02]
  decide +kernel

theorem checkedPart2Row1369Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1369 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1369 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1369Mark03]
  decide +kernel

theorem checkedPart2Row1369Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1369 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1369 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1369Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1369 : indexedFinalGate seedPart2Row1369 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1369) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1369Mark00, checkedPart2Row1369Mark01, checkedPart2Row1369Mark02, checkedPart2Row1369Mark03, checkedPart2Row1369Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1369

theorem checkedPart2Row1370Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1370 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1370 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1370Mark00]
  decide +kernel

theorem checkedPart2Row1370Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1370 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1370 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1370Mark01]
  decide +kernel

theorem checkedPart2Row1370Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1370 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1370 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1370Mark02]
  decide +kernel

theorem checkedPart2Row1370Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1370 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1370 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1370Mark03]
  decide +kernel

theorem checkedPart2Row1370Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1370 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1370 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1370Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1370 : indexedFinalGate seedPart2Row1370 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1370) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1370Mark00, checkedPart2Row1370Mark01, checkedPart2Row1370Mark02, checkedPart2Row1370Mark03, checkedPart2Row1370Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1370

theorem checkedPart2Row1371Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1371 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1371 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1371Mark00]
  decide +kernel

theorem checkedPart2Row1371Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1371 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1371 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1371Mark01]
  decide +kernel

theorem checkedPart2Row1371Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1371 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1371 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1371Mark02]
  decide +kernel

theorem checkedPart2Row1371Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1371 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1371 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1371Mark03]
  decide +kernel

theorem checkedPart2Row1371Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1371 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1371 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1371Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1371 : indexedFinalGate seedPart2Row1371 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1371) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1371Mark00, checkedPart2Row1371Mark01, checkedPart2Row1371Mark02, checkedPart2Row1371Mark03, checkedPart2Row1371Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1371

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
