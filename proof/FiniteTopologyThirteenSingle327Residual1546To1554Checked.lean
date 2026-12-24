module

public import FiniteTopologyThirteenSingle327Residual1546To1554Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1546Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1546 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1546 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1546Mark00]
  decide +kernel

theorem checkedPart2Row1546Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1546 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1546 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1546Mark01]
  decide +kernel

theorem checkedPart2Row1546Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1546 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1546 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1546Mark02]
  decide +kernel

theorem checkedPart2Row1546Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1546 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1546 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1546Mark03]
  decide +kernel

theorem checkedPart2Row1546Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1546 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1546 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1546Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1546 : indexedFinalGate seedPart2Row1546 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1546) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1546Mark00, checkedPart2Row1546Mark01, checkedPart2Row1546Mark02, checkedPart2Row1546Mark03, checkedPart2Row1546Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1546

theorem checkedPart2Row1547Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1547 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1547 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1547Mark00]
  decide +kernel

theorem checkedPart2Row1547Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1547 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1547 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1547Mark01]
  decide +kernel

theorem checkedPart2Row1547Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1547 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1547 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1547Mark02]
  decide +kernel

theorem checkedPart2Row1547Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1547 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1547 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1547Mark03]
  decide +kernel

theorem checkedPart2Row1547Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1547 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1547 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1547Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1547 : indexedFinalGate seedPart2Row1547 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1547) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1547Mark00, checkedPart2Row1547Mark01, checkedPart2Row1547Mark02, checkedPart2Row1547Mark03, checkedPart2Row1547Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1547

theorem checkedPart2Row1548Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1548 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1548 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1548Mark01]
  decide +kernel

theorem checkedPart2Row1548Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1548 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1548 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1548Mark02]
  decide +kernel

theorem checkedPart2Row1548Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1548 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1548 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1548Mark03]
  decide +kernel

theorem checkedPart2Row1548Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1548 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1548 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1548Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1548 : indexedFinalGate seedPart2Row1548 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1548) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1548Mark01, checkedPart2Row1548Mark02, checkedPart2Row1548Mark03, checkedPart2Row1548Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1548

theorem checkedPart2Row1549Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1549 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1549 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1549Mark00]
  decide +kernel

theorem checkedPart2Row1549Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1549 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1549 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1549Mark01]
  decide +kernel

theorem checkedPart2Row1549Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1549 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1549 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1549Mark02]
  decide +kernel

theorem checkedPart2Row1549Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1549 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1549 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1549Mark03]
  decide +kernel

theorem checkedPart2Row1549Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1549 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1549 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1549Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1549 : indexedFinalGate seedPart2Row1549 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1549) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1549Mark00, checkedPart2Row1549Mark01, checkedPart2Row1549Mark02, checkedPart2Row1549Mark03, checkedPart2Row1549Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1549

theorem checkedPart2Row1550Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1550 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1550 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1550Mark00]
  decide +kernel

theorem checkedPart2Row1550Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1550 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1550 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1550Mark01]
  decide +kernel

theorem checkedPart2Row1550Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1550 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1550 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1550Mark02]
  decide +kernel

theorem checkedPart2Row1550Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1550 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1550 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1550Mark03]
  decide +kernel

theorem checkedPart2Row1550Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1550 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1550 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1550Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1550 : indexedFinalGate seedPart2Row1550 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1550) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1550Mark00, checkedPart2Row1550Mark01, checkedPart2Row1550Mark02, checkedPart2Row1550Mark03, checkedPart2Row1550Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1550

theorem checkedPart2Row1551Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1551 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1551 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1551Mark00]
  decide +kernel

theorem checkedPart2Row1551Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1551 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1551 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1551Mark01]
  decide +kernel

theorem checkedPart2Row1551Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1551 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1551 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1551Mark02]
  decide +kernel

theorem checkedPart2Row1551Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1551 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1551 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1551Mark03]
  decide +kernel

theorem checkedPart2Row1551Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1551 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1551 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1551Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1551 : indexedFinalGate seedPart2Row1551 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1551) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1551Mark00, checkedPart2Row1551Mark01, checkedPart2Row1551Mark02, checkedPart2Row1551Mark03, checkedPart2Row1551Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1551

theorem checkedPart2Row1552Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1552 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1552 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1552Mark00]
  decide +kernel

theorem checkedPart2Row1552Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1552 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1552 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1552Mark01]
  decide +kernel

theorem checkedPart2Row1552Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1552 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1552 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1552Mark02]
  decide +kernel

theorem checkedPart2Row1552Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1552 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1552 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1552Mark03]
  decide +kernel

theorem checkedPart2Row1552Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1552 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1552 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1552Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1552 : indexedFinalGate seedPart2Row1552 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1552) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1552Mark00, checkedPart2Row1552Mark01, checkedPart2Row1552Mark02, checkedPart2Row1552Mark03, checkedPart2Row1552Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1552

theorem checkedPart2Row1553Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1553 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1553 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1553Mark00]
  decide +kernel

theorem checkedPart2Row1553Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1553 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1553 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1553Mark01]
  decide +kernel

theorem checkedPart2Row1553Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1553 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1553 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1553Mark02]
  decide +kernel

theorem checkedPart2Row1553Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1553 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1553 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1553Mark03]
  decide +kernel

theorem checkedPart2Row1553Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1553 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1553 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1553Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1553 : indexedFinalGate seedPart2Row1553 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1553) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1553Mark00, checkedPart2Row1553Mark01, checkedPart2Row1553Mark02, checkedPart2Row1553Mark03, checkedPart2Row1553Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1553

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
