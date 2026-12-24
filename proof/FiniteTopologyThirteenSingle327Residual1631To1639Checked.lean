module

public import FiniteTopologyThirteenSingle327Residual1631To1639Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1631Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1631 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1631 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1631Mark00]
  decide +kernel

theorem checkedPart2Row1631Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1631 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1631 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1631Mark01]
  decide +kernel

theorem checkedPart2Row1631Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1631 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1631 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1631Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1631 : indexedFinalGate seedPart2Row1631 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1631) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1631Mark00, checkedPart2Row1631Mark01, checkedPart2Row1631Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1631

theorem checkedPart2Row1632Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1632 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1632 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1632Mark00]
  decide +kernel

theorem checkedPart2Row1632Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1632 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1632 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1632Mark01]
  decide +kernel

theorem checkedPart2Row1632Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1632 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1632 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1632Mark02]
  decide +kernel

theorem checkedPart2Row1632Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1632 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1632 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1632Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1632 : indexedFinalGate seedPart2Row1632 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1632) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1632Mark00, checkedPart2Row1632Mark01, checkedPart2Row1632Mark02, checkedPart2Row1632Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1632

theorem checkedPart2Row1633Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1633 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1633 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1633Mark00]
  decide +kernel

theorem checkedPart2Row1633Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1633 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1633 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1633Mark01]
  decide +kernel

theorem checkedPart2Row1633Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1633 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1633 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1633Mark02]
  decide +kernel

theorem checkedPart2Row1633Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1633 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1633 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1633Mark03]
  decide +kernel

theorem checkedPart2Row1633Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1633 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1633 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1633Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1633 : indexedFinalGate seedPart2Row1633 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1633) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1633Mark00, checkedPart2Row1633Mark01, checkedPart2Row1633Mark02, checkedPart2Row1633Mark03, checkedPart2Row1633Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1633

theorem checkedPart2Row1634Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1634 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1634 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1634Mark00]
  decide +kernel

theorem checkedPart2Row1634Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1634 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1634 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1634Mark01]
  decide +kernel

theorem checkedPart2Row1634Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1634 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1634 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1634Mark02]
  decide +kernel

theorem checkedPart2Row1634Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1634 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1634 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1634Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1634 : indexedFinalGate seedPart2Row1634 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1634) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1634Mark00, checkedPart2Row1634Mark01, checkedPart2Row1634Mark02, checkedPart2Row1634Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1634

theorem checkedPart2Row1635Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1635 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1635 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1635Mark00]
  decide +kernel

theorem checkedPart2Row1635Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1635 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1635 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1635Mark01]
  decide +kernel

theorem checkedPart2Row1635Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1635 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1635 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1635Mark02]
  decide +kernel

theorem checkedPart2Row1635Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1635 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1635 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1635Mark03]
  decide +kernel

theorem checkedPart2Row1635Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1635 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1635 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1635Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1635 : indexedFinalGate seedPart2Row1635 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1635) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1635Mark00, checkedPart2Row1635Mark01, checkedPart2Row1635Mark02, checkedPart2Row1635Mark03, checkedPart2Row1635Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1635

theorem checkedPart2Row1636Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1636 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1636 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1636Mark00]
  decide +kernel

theorem checkedPart2Row1636Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1636 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1636 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1636Mark01]
  decide +kernel

theorem checkedPart2Row1636Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1636 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1636 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1636Mark02]
  decide +kernel

theorem checkedPart2Row1636Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1636 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1636 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1636Mark03]
  decide +kernel

theorem checkedPart2Row1636Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1636 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1636 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1636Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1636 : indexedFinalGate seedPart2Row1636 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1636) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1636Mark00, checkedPart2Row1636Mark01, checkedPart2Row1636Mark02, checkedPart2Row1636Mark03, checkedPart2Row1636Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1636

theorem checkedPart2Row1637Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1637 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1637 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1637Mark00]
  decide +kernel

theorem checkedPart2Row1637Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1637 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1637 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1637Mark01]
  decide +kernel

theorem checkedPart2Row1637Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1637 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1637 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1637Mark02]
  decide +kernel

theorem checkedPart2Row1637Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1637 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1637 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1637Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1637 : indexedFinalGate seedPart2Row1637 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1637) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1637Mark00, checkedPart2Row1637Mark01, checkedPart2Row1637Mark02, checkedPart2Row1637Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1637

theorem checkedPart2Row1638Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1638 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1638 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1638Mark00]
  decide +kernel

theorem checkedPart2Row1638Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1638 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1638 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1638Mark01]
  decide +kernel

theorem checkedPart2Row1638Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1638 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1638 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1638Mark02]
  decide +kernel

theorem checkedPart2Row1638Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1638 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1638 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1638Mark03]
  decide +kernel

theorem checkedPart2Row1638Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1638 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1638 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1638Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1638 : indexedFinalGate seedPart2Row1638 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1638) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1638Mark00, checkedPart2Row1638Mark01, checkedPart2Row1638Mark02, checkedPart2Row1638Mark03, checkedPart2Row1638Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1638

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
