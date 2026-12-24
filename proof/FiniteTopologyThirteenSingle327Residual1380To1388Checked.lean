module

public import FiniteTopologyThirteenSingle327Residual1380To1388Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1380Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1380 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1380 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1380Mark00]
  decide +kernel

theorem checkedPart2Row1380Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1380 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1380 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1380Mark01]
  decide +kernel

theorem checkedPart2Row1380Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1380 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1380 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1380Mark02]
  decide +kernel

theorem checkedPart2Row1380Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1380 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1380 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1380Mark03]
  decide +kernel

theorem checkedPart2Row1380Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1380 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1380 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1380Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1380 : indexedFinalGate seedPart2Row1380 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1380) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1380Mark00, checkedPart2Row1380Mark01, checkedPart2Row1380Mark02, checkedPart2Row1380Mark03, checkedPart2Row1380Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1380

theorem checkedPart2Row1381Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1381 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1381 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1381Mark00]
  decide +kernel

theorem checkedPart2Row1381Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1381 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1381 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1381Mark01]
  decide +kernel

theorem checkedPart2Row1381Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1381 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1381 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1381Mark02]
  decide +kernel

theorem checkedPart2Row1381Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1381 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1381 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1381Mark03]
  decide +kernel

theorem checkedPart2Row1381Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1381 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1381 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1381Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1381 : indexedFinalGate seedPart2Row1381 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1381) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1381Mark00, checkedPart2Row1381Mark01, checkedPart2Row1381Mark02, checkedPart2Row1381Mark03, checkedPart2Row1381Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1381

theorem checkedPart2Row1382Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1382 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1382 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1382Mark00]
  decide +kernel

theorem checkedPart2Row1382Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1382 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1382 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1382Mark01]
  decide +kernel

theorem checkedPart2Row1382Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1382 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1382 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1382Mark02]
  decide +kernel

theorem checkedPart2Row1382Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1382 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1382 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1382Mark03]
  decide +kernel

theorem checkedPart2Row1382Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1382 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1382 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1382Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1382 : indexedFinalGate seedPart2Row1382 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1382) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1382Mark00, checkedPart2Row1382Mark01, checkedPart2Row1382Mark02, checkedPart2Row1382Mark03, checkedPart2Row1382Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1382

theorem checkedPart2Row1383Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1383 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1383 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1383Mark00]
  decide +kernel

theorem checkedPart2Row1383Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1383 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1383 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1383Mark01]
  decide +kernel

theorem checkedPart2Row1383Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1383 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1383 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1383Mark02]
  decide +kernel

theorem checkedPart2Row1383Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1383 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1383 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1383Mark03]
  decide +kernel

theorem checkedPart2Row1383Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1383 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1383 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1383Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1383 : indexedFinalGate seedPart2Row1383 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1383) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1383Mark00, checkedPart2Row1383Mark01, checkedPart2Row1383Mark02, checkedPart2Row1383Mark03, checkedPart2Row1383Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1383

theorem checkedPart2Row1384Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1384 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1384 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1384Mark00]
  decide +kernel

theorem checkedPart2Row1384Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1384 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1384 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1384Mark01]
  decide +kernel

theorem checkedPart2Row1384Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1384 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1384 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1384Mark02]
  decide +kernel

theorem checkedPart2Row1384Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1384 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1384 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1384Mark03]
  decide +kernel

theorem checkedPart2Row1384Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1384 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1384 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1384Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1384 : indexedFinalGate seedPart2Row1384 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1384) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1384Mark00, checkedPart2Row1384Mark01, checkedPart2Row1384Mark02, checkedPart2Row1384Mark03, checkedPart2Row1384Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1384

theorem checkedPart2Row1385Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1385 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1385 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1385Mark00]
  decide +kernel

theorem checkedPart2Row1385Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1385 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1385 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1385Mark01]
  decide +kernel

theorem checkedPart2Row1385Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1385 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1385 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1385Mark02]
  decide +kernel

theorem checkedPart2Row1385Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1385 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1385 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1385Mark03]
  decide +kernel

theorem checkedPart2Row1385Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1385 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1385 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1385Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1385 : indexedFinalGate seedPart2Row1385 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1385) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1385Mark00, checkedPart2Row1385Mark01, checkedPart2Row1385Mark02, checkedPart2Row1385Mark03, checkedPart2Row1385Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1385

theorem checkedPart2Row1386Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1386 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1386 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1386Mark00]
  decide +kernel

theorem checkedPart2Row1386Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1386 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1386 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1386Mark01]
  decide +kernel

theorem checkedPart2Row1386Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1386 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1386 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1386Mark02]
  decide +kernel

theorem checkedPart2Row1386Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1386 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1386 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1386Mark03]
  decide +kernel

theorem checkedPart2Row1386Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1386 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1386 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1386Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1386 : indexedFinalGate seedPart2Row1386 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1386) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1386Mark00, checkedPart2Row1386Mark01, checkedPart2Row1386Mark02, checkedPart2Row1386Mark03, checkedPart2Row1386Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1386

theorem checkedPart2Row1387Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1387 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1387 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1387Mark00]
  decide +kernel

theorem checkedPart2Row1387Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1387 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1387 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1387Mark01]
  decide +kernel

theorem checkedPart2Row1387Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1387 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1387 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1387Mark02]
  decide +kernel

theorem checkedPart2Row1387Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1387 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1387 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1387Mark03]
  decide +kernel

theorem checkedPart2Row1387Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1387 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1387 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1387Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1387 : indexedFinalGate seedPart2Row1387 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1387) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1387Mark00, checkedPart2Row1387Mark01, checkedPart2Row1387Mark02, checkedPart2Row1387Mark03, checkedPart2Row1387Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1387

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
