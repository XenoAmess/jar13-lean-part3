module

public import FiniteTopologyThirteenSingle327Residual1576To1584Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1576Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1576 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1576 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1576Mark00]
  decide +kernel

theorem checkedPart2Row1576Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1576 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1576 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1576Mark01]
  decide +kernel

theorem checkedPart2Row1576Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1576 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1576 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1576Mark02]
  decide +kernel

theorem checkedPart2Row1576Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1576 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1576 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1576Mark03]
  decide +kernel

theorem checkedPart2Row1576Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1576 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1576 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1576Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1576 : indexedFinalGate seedPart2Row1576 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1576) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1576Mark00, checkedPart2Row1576Mark01, checkedPart2Row1576Mark02, checkedPart2Row1576Mark03, checkedPart2Row1576Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1576

theorem checkedPart2Row1577Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1577 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1577 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1577Mark00]
  decide +kernel

theorem checkedPart2Row1577Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1577 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1577 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1577Mark01]
  decide +kernel

theorem checkedPart2Row1577Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1577 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1577 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1577Mark02]
  decide +kernel

theorem checkedPart2Row1577Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1577 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1577 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1577Mark03]
  decide +kernel

theorem checkedPart2Row1577Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1577 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1577 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1577Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1577 : indexedFinalGate seedPart2Row1577 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1577) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1577Mark00, checkedPart2Row1577Mark01, checkedPart2Row1577Mark02, checkedPart2Row1577Mark03, checkedPart2Row1577Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1577

theorem checkedPart2Row1578Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1578 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1578 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1578Mark01]
  decide +kernel

theorem checkedPart2Row1578Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1578 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1578 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1578Mark02]
  decide +kernel

theorem checkedPart2Row1578Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1578 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1578 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1578Mark03]
  decide +kernel

theorem checkedPart2Row1578Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1578 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1578 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1578Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1578 : indexedFinalGate seedPart2Row1578 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1578) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1578Mark01, checkedPart2Row1578Mark02, checkedPart2Row1578Mark03, checkedPart2Row1578Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1578

theorem checkedPart2Row1579Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1579 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1579 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1579Mark00]
  decide +kernel

theorem checkedPart2Row1579Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1579 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1579 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1579Mark01]
  decide +kernel

theorem checkedPart2Row1579Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1579 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1579 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1579Mark02]
  decide +kernel

theorem checkedPart2Row1579Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1579 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1579 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1579Mark03]
  decide +kernel

theorem checkedPart2Row1579Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1579 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1579 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1579Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1579 : indexedFinalGate seedPart2Row1579 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1579) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1579Mark00, checkedPart2Row1579Mark01, checkedPart2Row1579Mark02, checkedPart2Row1579Mark03, checkedPart2Row1579Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1579

theorem checkedPart2Row1580Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1580 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1580 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1580Mark00]
  decide +kernel

theorem checkedPart2Row1580Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1580 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1580 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1580Mark01]
  decide +kernel

theorem checkedPart2Row1580Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1580 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1580 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1580Mark02]
  decide +kernel

theorem checkedPart2Row1580Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1580 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1580 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1580Mark03]
  decide +kernel

theorem checkedPart2Row1580Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1580 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1580 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1580Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1580 : indexedFinalGate seedPart2Row1580 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1580) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1580Mark00, checkedPart2Row1580Mark01, checkedPart2Row1580Mark02, checkedPart2Row1580Mark03, checkedPart2Row1580Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1580

theorem checkedPart2Row1581Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1581 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1581 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1581Mark00]
  decide +kernel

theorem checkedPart2Row1581Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1581 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1581 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1581Mark01]
  decide +kernel

theorem checkedPart2Row1581Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1581 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1581 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1581Mark02]
  decide +kernel

theorem checkedPart2Row1581Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1581 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1581 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1581Mark03]
  decide +kernel

theorem checkedPart2Row1581Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1581 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1581 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1581Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1581 : indexedFinalGate seedPart2Row1581 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1581) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1581Mark00, checkedPart2Row1581Mark01, checkedPart2Row1581Mark02, checkedPart2Row1581Mark03, checkedPart2Row1581Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1581

theorem checkedPart2Row1582Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1582 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1582 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1582Mark00]
  decide +kernel

theorem checkedPart2Row1582Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1582 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1582 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1582Mark01]
  decide +kernel

theorem checkedPart2Row1582Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1582 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1582 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1582Mark02]
  decide +kernel

theorem checkedPart2Row1582Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1582 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1582 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1582Mark03]
  decide +kernel

theorem checkedPart2Row1582Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1582 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1582 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1582Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1582 : indexedFinalGate seedPart2Row1582 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1582) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1582Mark00, checkedPart2Row1582Mark01, checkedPart2Row1582Mark02, checkedPart2Row1582Mark03, checkedPart2Row1582Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1582

theorem checkedPart2Row1583Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1583 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1583 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1583Mark00]
  decide +kernel

theorem checkedPart2Row1583Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1583 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1583 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1583Mark01]
  decide +kernel

theorem checkedPart2Row1583Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1583 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1583 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1583Mark02]
  decide +kernel

theorem checkedPart2Row1583Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1583 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1583 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1583Mark03]
  decide +kernel

theorem checkedPart2Row1583Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1583 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1583 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1583Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1583 : indexedFinalGate seedPart2Row1583 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1583) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1583Mark00, checkedPart2Row1583Mark01, checkedPart2Row1583Mark02, checkedPart2Row1583Mark03, checkedPart2Row1583Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1583

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
