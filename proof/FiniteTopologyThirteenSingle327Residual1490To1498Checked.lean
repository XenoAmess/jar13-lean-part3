module

public import FiniteTopologyThirteenSingle327Residual1490To1498Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1490Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1490 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1490 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1490Mark00]
  decide +kernel

theorem checkedPart2Row1490Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1490 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1490 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1490Mark01]
  decide +kernel

theorem checkedPart2Row1490Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1490 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1490 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1490Mark02]
  decide +kernel

theorem checkedPart2Row1490Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1490 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1490 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1490Mark03]
  decide +kernel

theorem checkedPart2Row1490Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1490 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1490 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1490Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1490 : indexedFinalGate seedPart2Row1490 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1490) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1490Mark00, checkedPart2Row1490Mark01, checkedPart2Row1490Mark02, checkedPart2Row1490Mark03, checkedPart2Row1490Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1490

theorem checkedPart2Row1491Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1491 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1491 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1491Mark00]
  decide +kernel

theorem checkedPart2Row1491Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1491 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1491 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1491Mark01]
  decide +kernel

theorem checkedPart2Row1491Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1491 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1491 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1491Mark02]
  decide +kernel

theorem checkedPart2Row1491Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1491 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1491 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1491Mark03]
  decide +kernel

theorem checkedPart2Row1491Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1491 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1491 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1491Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1491 : indexedFinalGate seedPart2Row1491 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1491) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1491Mark00, checkedPart2Row1491Mark01, checkedPart2Row1491Mark02, checkedPart2Row1491Mark03, checkedPart2Row1491Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1491

theorem checkedPart2Row1492Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1492 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1492 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1492Mark00]
  decide +kernel

theorem checkedPart2Row1492Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1492 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1492 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1492Mark01]
  decide +kernel

theorem checkedPart2Row1492Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1492 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1492 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1492Mark02]
  decide +kernel

theorem checkedPart2Row1492Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1492 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1492 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1492Mark03]
  decide +kernel

theorem checkedPart2Row1492Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1492 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1492 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1492Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1492 : indexedFinalGate seedPart2Row1492 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1492) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1492Mark00, checkedPart2Row1492Mark01, checkedPart2Row1492Mark02, checkedPart2Row1492Mark03, checkedPart2Row1492Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1492

theorem checkedPart2Row1493Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1493 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1493 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1493Mark00]
  decide +kernel

theorem checkedPart2Row1493Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1493 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1493 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1493Mark01]
  decide +kernel

theorem checkedPart2Row1493Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1493 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1493 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1493Mark02]
  decide +kernel

theorem checkedPart2Row1493Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1493 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1493 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1493Mark03]
  decide +kernel

theorem checkedPart2Row1493Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1493 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1493 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1493Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1493 : indexedFinalGate seedPart2Row1493 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1493) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1493Mark00, checkedPart2Row1493Mark01, checkedPart2Row1493Mark02, checkedPart2Row1493Mark03, checkedPart2Row1493Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1493

theorem checkedPart2Row1494Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1494 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1494 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1494Mark00]
  decide +kernel

theorem checkedPart2Row1494Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1494 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1494 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1494Mark01]
  decide +kernel

theorem checkedPart2Row1494Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1494 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1494 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1494Mark02]
  decide +kernel

theorem checkedPart2Row1494Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1494 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1494 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1494Mark03]
  decide +kernel

theorem checkedPart2Row1494Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1494 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1494 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1494Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1494 : indexedFinalGate seedPart2Row1494 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1494) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1494Mark00, checkedPart2Row1494Mark01, checkedPart2Row1494Mark02, checkedPart2Row1494Mark03, checkedPart2Row1494Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1494

theorem checkedPart2Row1495Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1495 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1495 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1495Mark00]
  decide +kernel

theorem checkedPart2Row1495Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1495 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1495 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1495Mark01]
  decide +kernel

theorem checkedPart2Row1495Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1495 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1495 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1495Mark02]
  decide +kernel

theorem checkedPart2Row1495Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1495 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1495 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1495Mark03]
  decide +kernel

theorem checkedPart2Row1495Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1495 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1495 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1495Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1495 : indexedFinalGate seedPart2Row1495 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1495) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1495Mark00, checkedPart2Row1495Mark01, checkedPart2Row1495Mark02, checkedPart2Row1495Mark03, checkedPart2Row1495Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1495

theorem checkedPart2Row1496Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1496 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1496 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1496Mark00]
  decide +kernel

theorem checkedPart2Row1496Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1496 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1496 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1496Mark01]
  decide +kernel

theorem checkedPart2Row1496Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1496 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1496 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1496Mark02]
  decide +kernel

theorem checkedPart2Row1496Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1496 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1496 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1496Mark03]
  decide +kernel

theorem checkedPart2Row1496Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1496 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1496 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1496Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1496 : indexedFinalGate seedPart2Row1496 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1496) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1496Mark00, checkedPart2Row1496Mark01, checkedPart2Row1496Mark02, checkedPart2Row1496Mark03, checkedPart2Row1496Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1496

theorem checkedPart2Row1497Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1497 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1497 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1497Mark00]
  decide +kernel

theorem checkedPart2Row1497Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1497 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1497 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1497Mark01]
  decide +kernel

theorem checkedPart2Row1497Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1497 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1497 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1497Mark02]
  decide +kernel

theorem checkedPart2Row1497Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1497 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1497 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1497Mark03]
  decide +kernel

theorem checkedPart2Row1497Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1497 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1497 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1497Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1497 : indexedFinalGate seedPart2Row1497 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1497) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1497Mark00, checkedPart2Row1497Mark01, checkedPart2Row1497Mark02, checkedPart2Row1497Mark03, checkedPart2Row1497Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1497

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
