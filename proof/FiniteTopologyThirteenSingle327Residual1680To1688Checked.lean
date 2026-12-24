module

public import FiniteTopologyThirteenSingle327Residual1680To1688Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1680Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1680 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1680 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1680Mark00]
  decide +kernel

theorem checkedPart2Row1680Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1680 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1680 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1680Mark01]
  decide +kernel

theorem checkedPart2Row1680Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1680 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1680 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1680Mark02]
  decide +kernel

theorem checkedPart2Row1680Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1680 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1680 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1680Mark03]
  decide +kernel

theorem checkedPart2Row1680Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1680 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1680 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1680Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1680 : indexedFinalGate seedPart2Row1680 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1680) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1680Mark00, checkedPart2Row1680Mark01, checkedPart2Row1680Mark02, checkedPart2Row1680Mark03, checkedPart2Row1680Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1680

theorem checkedPart2Row1681Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1681 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1681 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1681Mark00]
  decide +kernel

theorem checkedPart2Row1681Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1681 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1681 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1681Mark01]
  decide +kernel

theorem checkedPart2Row1681Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1681 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1681 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1681Mark02]
  decide +kernel

theorem checkedPart2Row1681Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1681 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1681 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1681Mark03]
  decide +kernel

theorem checkedPart2Row1681Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1681 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1681 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1681Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1681 : indexedFinalGate seedPart2Row1681 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1681) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1681Mark00, checkedPart2Row1681Mark01, checkedPart2Row1681Mark02, checkedPart2Row1681Mark03, checkedPart2Row1681Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1681

theorem checkedPart2Row1682Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1682 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1682 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1682Mark00]
  decide +kernel

theorem checkedPart2Row1682Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1682 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1682 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1682Mark01]
  decide +kernel

theorem checkedPart2Row1682Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1682 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1682 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1682Mark02]
  decide +kernel

theorem checkedPart2Row1682Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1682 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1682 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1682Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1682 : indexedFinalGate seedPart2Row1682 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1682) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1682Mark00, checkedPart2Row1682Mark01, checkedPart2Row1682Mark02, checkedPart2Row1682Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1682

theorem checkedPart2Row1683Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1683 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1683 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1683Mark00]
  decide +kernel

theorem checkedPart2Row1683Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1683 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1683 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1683Mark01]
  decide +kernel

theorem checkedPart2Row1683Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1683 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1683 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1683Mark02]
  decide +kernel

theorem checkedPart2Row1683Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1683 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1683 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1683Mark03]
  decide +kernel

theorem checkedPart2Row1683Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1683 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1683 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1683Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1683 : indexedFinalGate seedPart2Row1683 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1683) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1683Mark00, checkedPart2Row1683Mark01, checkedPart2Row1683Mark02, checkedPart2Row1683Mark03, checkedPart2Row1683Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1683

theorem checkedPart2Row1684Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1684 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1684 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1684Mark00]
  decide +kernel

theorem checkedPart2Row1684Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1684 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1684 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1684Mark01]
  decide +kernel

theorem checkedPart2Row1684Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1684 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1684 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1684Mark02]
  decide +kernel

theorem checkedPart2Row1684Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1684 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1684 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1684Mark03]
  decide +kernel

theorem checkedPart2Row1684Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1684 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1684 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1684Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1684 : indexedFinalGate seedPart2Row1684 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1684) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1684Mark00, checkedPart2Row1684Mark01, checkedPart2Row1684Mark02, checkedPart2Row1684Mark03, checkedPart2Row1684Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1684

theorem checkedPart2Row1685Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1685 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1685 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1685Mark00]
  decide +kernel

theorem checkedPart2Row1685Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1685 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1685 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1685Mark01]
  decide +kernel

theorem checkedPart2Row1685Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1685 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1685 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1685Mark02]
  decide +kernel

theorem checkedPart2Row1685Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1685 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1685 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1685Mark03]
  decide +kernel

theorem checkedPart2Row1685Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1685 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1685 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1685Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1685 : indexedFinalGate seedPart2Row1685 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1685) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1685Mark00, checkedPart2Row1685Mark01, checkedPart2Row1685Mark02, checkedPart2Row1685Mark03, checkedPart2Row1685Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1685

theorem checkedPart2Row1686Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1686 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1686 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1686Mark00]
  decide +kernel

theorem checkedPart2Row1686Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1686 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1686 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1686Mark01]
  decide +kernel

theorem checkedPart2Row1686Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1686 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1686 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1686Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1686 : indexedFinalGate seedPart2Row1686 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1686) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1686Mark00, checkedPart2Row1686Mark01, checkedPart2Row1686Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1686

theorem checkedPart2Row1687Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1687 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1687 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1687Mark00]
  decide +kernel

theorem checkedPart2Row1687Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1687 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1687 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1687Mark01]
  decide +kernel

theorem checkedPart2Row1687Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1687 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1687 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1687Mark02]
  decide +kernel

theorem checkedPart2Row1687Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1687 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1687 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1687Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1687 : indexedFinalGate seedPart2Row1687 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1687) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1687Mark00, checkedPart2Row1687Mark01, checkedPart2Row1687Mark02, checkedPart2Row1687Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1687

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
