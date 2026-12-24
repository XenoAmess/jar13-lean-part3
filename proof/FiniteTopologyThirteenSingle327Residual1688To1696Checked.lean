module

public import FiniteTopologyThirteenSingle327Residual1688To1696Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1688Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1688 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1688 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1688Mark00]
  decide +kernel

theorem checkedPart2Row1688Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1688 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1688 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1688Mark01]
  decide +kernel

theorem checkedPart2Row1688Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1688 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1688 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1688Mark02]
  decide +kernel

theorem checkedPart2Row1688Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1688 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1688 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1688Mark03]
  decide +kernel

theorem checkedPart2Row1688Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1688 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1688 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1688Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1688 : indexedFinalGate seedPart2Row1688 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1688) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1688Mark00, checkedPart2Row1688Mark01, checkedPart2Row1688Mark02, checkedPart2Row1688Mark03, checkedPart2Row1688Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1688

theorem checkedPart2Row1689Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1689 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1689 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1689Mark00]
  decide +kernel

theorem checkedPart2Row1689Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1689 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1689 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1689Mark01]
  decide +kernel

theorem checkedPart2Row1689Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1689 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1689 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1689Mark02]
  decide +kernel

theorem checkedPart2Row1689Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1689 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1689 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1689Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1689 : indexedFinalGate seedPart2Row1689 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1689) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1689Mark00, checkedPart2Row1689Mark01, checkedPart2Row1689Mark02, checkedPart2Row1689Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1689

theorem checkedPart2Row1690Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1690 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1690 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1690Mark00]
  decide +kernel

theorem checkedPart2Row1690Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1690 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1690 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1690Mark01]
  decide +kernel

theorem checkedPart2Row1690Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1690 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1690 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1690Mark02]
  decide +kernel

theorem checkedPart2Row1690Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1690 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1690 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1690Mark03]
  decide +kernel

theorem checkedPart2Row1690Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1690 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1690 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1690Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1690 : indexedFinalGate seedPart2Row1690 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1690) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1690Mark00, checkedPart2Row1690Mark01, checkedPart2Row1690Mark02, checkedPart2Row1690Mark03, checkedPart2Row1690Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1690

theorem checkedPart2Row1691Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1691 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1691 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1691Mark00]
  decide +kernel

theorem checkedPart2Row1691Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1691 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1691 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1691Mark01]
  decide +kernel

theorem checkedPart2Row1691Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1691 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1691 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1691Mark02]
  decide +kernel

theorem checkedPart2Row1691Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1691 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1691 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1691Mark03]
  decide +kernel

theorem checkedPart2Row1691Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1691 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1691 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1691Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1691 : indexedFinalGate seedPart2Row1691 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1691) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1691Mark00, checkedPart2Row1691Mark01, checkedPart2Row1691Mark02, checkedPart2Row1691Mark03, checkedPart2Row1691Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1691

theorem checkedPart2Row1692Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1692 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1692 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1692Mark00]
  decide +kernel

theorem checkedPart2Row1692Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1692 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1692 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1692Mark01]
  decide +kernel

theorem checkedPart2Row1692Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1692 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1692 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1692Mark02]
  decide +kernel

theorem checkedPart2Row1692Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1692 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1692 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1692Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1692 : indexedFinalGate seedPart2Row1692 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1692) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1692Mark00, checkedPart2Row1692Mark01, checkedPart2Row1692Mark02, checkedPart2Row1692Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1692

theorem checkedPart2Row1693Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1693 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1693 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1693Mark00]
  decide +kernel

theorem checkedPart2Row1693Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1693 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1693 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1693Mark01]
  decide +kernel

theorem checkedPart2Row1693Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1693 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1693 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1693Mark02]
  decide +kernel

theorem checkedPart2Row1693Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1693 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1693 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1693Mark03]
  decide +kernel

theorem checkedPart2Row1693Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1693 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1693 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1693Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1693 : indexedFinalGate seedPart2Row1693 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1693) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1693Mark00, checkedPart2Row1693Mark01, checkedPart2Row1693Mark02, checkedPart2Row1693Mark03, checkedPart2Row1693Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1693

theorem checkedPart2Row1694Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1694 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1694 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1694Mark00]
  decide +kernel

theorem checkedPart2Row1694Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1694 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1694 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1694Mark01]
  decide +kernel

theorem checkedPart2Row1694Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1694 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1694 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1694Mark02]
  decide +kernel

theorem checkedPart2Row1694Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1694 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1694 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1694Mark03]
  decide +kernel

theorem checkedPart2Row1694Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1694 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1694 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1694Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1694 : indexedFinalGate seedPart2Row1694 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1694) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1694Mark00, checkedPart2Row1694Mark01, checkedPart2Row1694Mark02, checkedPart2Row1694Mark03, checkedPart2Row1694Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1694

theorem checkedPart2Row1695Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1695 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1695 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1695Mark00]
  decide +kernel

theorem checkedPart2Row1695Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1695 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1695 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1695Mark01]
  decide +kernel

theorem checkedPart2Row1695Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1695 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1695 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1695Mark02]
  decide +kernel

theorem checkedPart2Row1695Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1695 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1695 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1695Mark03]
  decide +kernel

theorem checkedPart2Row1695Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1695 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1695 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1695Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1695 : indexedFinalGate seedPart2Row1695 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1695) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1695Mark00, checkedPart2Row1695Mark01, checkedPart2Row1695Mark02, checkedPart2Row1695Mark03, checkedPart2Row1695Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1695

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
