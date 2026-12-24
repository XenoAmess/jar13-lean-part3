module

public import FiniteTopologyThirteenSingle327Residual1765To1773Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1765Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1765 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1765 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1765Mark00]
  decide +kernel

theorem checkedPart2Row1765Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1765 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1765 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1765Mark01]
  decide +kernel

theorem checkedPart2Row1765Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1765 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1765 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1765Mark02]
  decide +kernel

theorem checkedPart2Row1765Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1765 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1765 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1765Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1765 : indexedFinalGate seedPart2Row1765 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1765) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1765Mark00, checkedPart2Row1765Mark01, checkedPart2Row1765Mark02, checkedPart2Row1765Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1765

theorem checkedPart2Row1766Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1766 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1766 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1766Mark00]
  decide +kernel

theorem checkedPart2Row1766Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1766 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1766 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1766Mark01]
  decide +kernel

theorem checkedPart2Row1766Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1766 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1766 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1766Mark02]
  decide +kernel

theorem checkedPart2Row1766Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1766 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1766 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1766Mark03]
  decide +kernel

theorem checkedPart2Row1766Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1766 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1766 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1766Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1766 : indexedFinalGate seedPart2Row1766 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1766) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1766Mark00, checkedPart2Row1766Mark01, checkedPart2Row1766Mark02, checkedPart2Row1766Mark03, checkedPart2Row1766Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1766

theorem checkedPart2Row1767Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1767 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1767 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1767Mark00]
  decide +kernel

theorem checkedPart2Row1767Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1767 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1767 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1767Mark01]
  decide +kernel

theorem checkedPart2Row1767Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1767 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1767 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1767Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1767 : indexedFinalGate seedPart2Row1767 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1767) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1767Mark00, checkedPart2Row1767Mark01, checkedPart2Row1767Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1767

theorem checkedPart2Row1768Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1768 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1768 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1768Mark00]
  decide +kernel

theorem checkedPart2Row1768Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1768 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1768 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1768Mark01]
  decide +kernel

theorem checkedPart2Row1768Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1768 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1768 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1768Mark02]
  decide +kernel

theorem checkedPart2Row1768Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1768 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1768 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1768Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1768 : indexedFinalGate seedPart2Row1768 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1768) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1768Mark00, checkedPart2Row1768Mark01, checkedPart2Row1768Mark02, checkedPart2Row1768Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1768

theorem checkedPart2Row1769Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1769 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1769 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1769Mark00]
  decide +kernel

theorem checkedPart2Row1769Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1769 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1769 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1769Mark01]
  decide +kernel

theorem checkedPart2Row1769Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1769 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1769 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1769Mark02]
  decide +kernel

theorem checkedPart2Row1769Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1769 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1769 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1769Mark03]
  decide +kernel

theorem checkedPart2Row1769Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1769 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1769 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1769Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1769 : indexedFinalGate seedPart2Row1769 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1769) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1769Mark00, checkedPart2Row1769Mark01, checkedPart2Row1769Mark02, checkedPart2Row1769Mark03, checkedPart2Row1769Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1769

theorem checkedPart2Row1770Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1770 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1770 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1770Mark00]
  decide +kernel

theorem checkedPart2Row1770Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1770 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1770 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1770Mark01]
  decide +kernel

theorem checkedPart2Row1770Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1770 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1770 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1770Mark02]
  decide +kernel

theorem checkedPart2Row1770Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1770 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1770 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1770Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1770 : indexedFinalGate seedPart2Row1770 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1770) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1770Mark00, checkedPart2Row1770Mark01, checkedPart2Row1770Mark02, checkedPart2Row1770Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1770

theorem checkedPart2Row1771Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1771 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1771 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1771Mark00]
  decide +kernel

theorem checkedPart2Row1771Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1771 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1771 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1771Mark01]
  decide +kernel

theorem checkedPart2Row1771Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1771 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1771 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1771Mark02]
  decide +kernel

theorem checkedPart2Row1771Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1771 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1771 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1771Mark03]
  decide +kernel

theorem checkedPart2Row1771Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1771 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1771 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1771Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1771 : indexedFinalGate seedPart2Row1771 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1771) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1771Mark00, checkedPart2Row1771Mark01, checkedPart2Row1771Mark02, checkedPart2Row1771Mark03, checkedPart2Row1771Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1771

theorem checkedPart2Row1772Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1772 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1772 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1772Mark00]
  decide +kernel

theorem checkedPart2Row1772Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1772 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1772 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1772Mark01]
  decide +kernel

theorem checkedPart2Row1772Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1772 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1772 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1772Mark02]
  decide +kernel

theorem checkedPart2Row1772Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1772 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1772 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1772Mark03]
  decide +kernel

theorem checkedPart2Row1772Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1772 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1772 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1772Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1772 : indexedFinalGate seedPart2Row1772 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1772) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1772Mark00, checkedPart2Row1772Mark01, checkedPart2Row1772Mark02, checkedPart2Row1772Mark03, checkedPart2Row1772Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1772

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
