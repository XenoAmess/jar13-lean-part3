module

public import FiniteTopologyThirteenSingle327Residual1647To1655Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1647Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1647 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1647 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1647Mark00]
  decide +kernel

theorem checkedPart2Row1647Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1647 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1647 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1647Mark01]
  decide +kernel

theorem checkedPart2Row1647Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1647 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1647 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1647Mark02]
  decide +kernel

theorem checkedPart2Row1647Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1647 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1647 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1647Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1647 : indexedFinalGate seedPart2Row1647 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1647) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1647Mark00, checkedPart2Row1647Mark01, checkedPart2Row1647Mark02, checkedPart2Row1647Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1647

theorem checkedPart2Row1648Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1648 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1648 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1648Mark00]
  decide +kernel

theorem checkedPart2Row1648Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1648 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1648 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1648Mark01]
  decide +kernel

theorem checkedPart2Row1648Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1648 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1648 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1648Mark02]
  decide +kernel

theorem checkedPart2Row1648Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1648 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1648 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1648Mark03]
  decide +kernel

theorem checkedPart2Row1648Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1648 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1648 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1648Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1648 : indexedFinalGate seedPart2Row1648 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1648) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1648Mark00, checkedPart2Row1648Mark01, checkedPart2Row1648Mark02, checkedPart2Row1648Mark03, checkedPart2Row1648Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1648

theorem checkedPart2Row1649Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1649 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1649 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1649Mark00]
  decide +kernel

theorem checkedPart2Row1649Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1649 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1649 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1649Mark01]
  decide +kernel

theorem checkedPart2Row1649Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1649 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1649 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1649Mark02]
  decide +kernel

theorem checkedPart2Row1649Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1649 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1649 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1649Mark03]
  decide +kernel

theorem checkedPart2Row1649Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1649 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1649 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1649Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1649 : indexedFinalGate seedPart2Row1649 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1649) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1649Mark00, checkedPart2Row1649Mark01, checkedPart2Row1649Mark02, checkedPart2Row1649Mark03, checkedPart2Row1649Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1649

theorem checkedPart2Row1650Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1650 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1650 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1650Mark00]
  decide +kernel

theorem checkedPart2Row1650Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1650 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1650 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1650Mark01]
  decide +kernel

theorem checkedPart2Row1650Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1650 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1650 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1650Mark02]
  decide +kernel

theorem checkedPart2Row1650Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1650 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1650 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1650Mark03]
  decide +kernel

theorem checkedPart2Row1650Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1650 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1650 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1650Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1650 : indexedFinalGate seedPart2Row1650 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1650) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1650Mark00, checkedPart2Row1650Mark01, checkedPart2Row1650Mark02, checkedPart2Row1650Mark03, checkedPart2Row1650Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1650

theorem checkedPart2Row1651Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1651 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1651 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1651Mark00]
  decide +kernel

theorem checkedPart2Row1651Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1651 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1651 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1651Mark01]
  decide +kernel

theorem checkedPart2Row1651Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1651 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1651 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1651Mark02]
  decide +kernel

theorem checkedPart2Row1651Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1651 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1651 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1651Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1651 : indexedFinalGate seedPart2Row1651 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1651) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1651Mark00, checkedPart2Row1651Mark01, checkedPart2Row1651Mark02, checkedPart2Row1651Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1651

theorem checkedPart2Row1652Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1652 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1652 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1652Mark00]
  decide +kernel

theorem checkedPart2Row1652Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1652 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1652 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1652Mark01]
  decide +kernel

theorem checkedPart2Row1652Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1652 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1652 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1652Mark02]
  decide +kernel

theorem checkedPart2Row1652Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1652 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1652 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1652Mark03]
  decide +kernel

theorem checkedPart2Row1652Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1652 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1652 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1652Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1652 : indexedFinalGate seedPart2Row1652 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1652) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1652Mark00, checkedPart2Row1652Mark01, checkedPart2Row1652Mark02, checkedPart2Row1652Mark03, checkedPart2Row1652Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1652

theorem checkedPart2Row1653Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1653 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1653 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1653Mark00]
  decide +kernel

theorem checkedPart2Row1653Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1653 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1653 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1653Mark01]
  decide +kernel

theorem checkedPart2Row1653Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1653 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1653 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1653Mark02]
  decide +kernel

theorem checkedPart2Row1653Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1653 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1653 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1653Mark03]
  decide +kernel

theorem checkedPart2Row1653Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1653 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1653 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1653Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1653 : indexedFinalGate seedPart2Row1653 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1653) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1653Mark00, checkedPart2Row1653Mark01, checkedPart2Row1653Mark02, checkedPart2Row1653Mark03, checkedPart2Row1653Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1653

theorem checkedPart2Row1654Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1654 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1654 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1654Mark00]
  decide +kernel

theorem checkedPart2Row1654Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1654 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1654 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1654Mark01]
  decide +kernel

theorem checkedPart2Row1654Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1654 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1654 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1654Mark02]
  decide +kernel

theorem checkedPart2Row1654Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1654 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1654 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1654Mark03]
  decide +kernel

theorem checkedPart2Row1654Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1654 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1654 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1654Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1654 : indexedFinalGate seedPart2Row1654 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1654) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1654Mark00, checkedPart2Row1654Mark01, checkedPart2Row1654Mark02, checkedPart2Row1654Mark03, checkedPart2Row1654Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1654

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
