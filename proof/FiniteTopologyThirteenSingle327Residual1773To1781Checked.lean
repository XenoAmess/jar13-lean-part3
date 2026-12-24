module

public import FiniteTopologyThirteenSingle327Residual1773To1781Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1773Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1773 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1773 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1773Mark00]
  decide +kernel

theorem checkedPart2Row1773Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1773 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1773 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1773Mark01]
  decide +kernel

theorem checkedPart2Row1773Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1773 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1773 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1773Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1773 : indexedFinalGate seedPart2Row1773 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1773) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1773Mark00, checkedPart2Row1773Mark01, checkedPart2Row1773Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1773

theorem checkedPart2Row1774Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1774 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1774 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1774Mark00]
  decide +kernel

theorem checkedPart2Row1774Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1774 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1774 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1774Mark01]
  decide +kernel

theorem checkedPart2Row1774Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1774 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1774 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1774Mark02]
  decide +kernel

theorem checkedPart2Row1774Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1774 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1774 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1774Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1774 : indexedFinalGate seedPart2Row1774 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1774) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1774Mark00, checkedPart2Row1774Mark01, checkedPart2Row1774Mark02, checkedPart2Row1774Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1774

theorem checkedPart2Row1775Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1775 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1775 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1775Mark00]
  decide +kernel

theorem checkedPart2Row1775Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1775 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1775 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1775Mark01]
  decide +kernel

theorem checkedPart2Row1775Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1775 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1775 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1775Mark02]
  decide +kernel

theorem checkedPart2Row1775Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1775 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1775 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1775Mark03]
  decide +kernel

theorem checkedPart2Row1775Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1775 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1775 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1775Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1775 : indexedFinalGate seedPart2Row1775 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1775) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1775Mark00, checkedPart2Row1775Mark01, checkedPart2Row1775Mark02, checkedPart2Row1775Mark03, checkedPart2Row1775Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1775

theorem checkedPart2Row1776Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1776 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1776 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1776Mark00]
  decide +kernel

theorem checkedPart2Row1776Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1776 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1776 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1776Mark01]
  decide +kernel

theorem checkedPart2Row1776Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1776 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1776 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1776Mark02]
  decide +kernel

theorem checkedPart2Row1776Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1776 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1776 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1776Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1776 : indexedFinalGate seedPart2Row1776 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1776) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1776Mark00, checkedPart2Row1776Mark01, checkedPart2Row1776Mark02, checkedPart2Row1776Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1776

theorem checkedPart2Row1777Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1777 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1777 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1777Mark00]
  decide +kernel

theorem checkedPart2Row1777Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1777 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1777 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1777Mark01]
  decide +kernel

theorem checkedPart2Row1777Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1777 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1777 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1777Mark02]
  decide +kernel

theorem checkedPart2Row1777Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1777 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1777 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1777Mark03]
  decide +kernel

theorem checkedPart2Row1777Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1777 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1777 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1777Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1777 : indexedFinalGate seedPart2Row1777 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1777) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1777Mark00, checkedPart2Row1777Mark01, checkedPart2Row1777Mark02, checkedPart2Row1777Mark03, checkedPart2Row1777Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1777

theorem checkedPart2Row1778Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1778 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1778 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1778Mark00]
  decide +kernel

theorem checkedPart2Row1778Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1778 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1778 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1778Mark01]
  decide +kernel

theorem checkedPart2Row1778Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1778 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1778 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1778Mark02]
  decide +kernel

theorem checkedPart2Row1778Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1778 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1778 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1778Mark03]
  decide +kernel

theorem checkedPart2Row1778Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1778 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1778 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1778Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1778 : indexedFinalGate seedPart2Row1778 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1778) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1778Mark00, checkedPart2Row1778Mark01, checkedPart2Row1778Mark02, checkedPart2Row1778Mark03, checkedPart2Row1778Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1778

theorem checkedPart2Row1779Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1779 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1779 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1779Mark00]
  decide +kernel

theorem checkedPart2Row1779Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1779 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1779 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1779Mark01]
  decide +kernel

theorem checkedPart2Row1779Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1779 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1779 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1779Mark02]
  decide +kernel

theorem checkedPart2Row1779Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1779 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1779 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1779Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1779 : indexedFinalGate seedPart2Row1779 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1779) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1779Mark00, checkedPart2Row1779Mark01, checkedPart2Row1779Mark02, checkedPart2Row1779Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1779

theorem checkedPart2Row1780Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1780 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1780 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1780Mark00]
  decide +kernel

theorem checkedPart2Row1780Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1780 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1780 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1780Mark01]
  decide +kernel

theorem checkedPart2Row1780Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1780 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1780 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1780Mark02]
  decide +kernel

theorem checkedPart2Row1780Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1780 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1780 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1780Mark03]
  decide +kernel

theorem checkedPart2Row1780Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1780 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1780 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1780Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1780 : indexedFinalGate seedPart2Row1780 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1780) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1780Mark00, checkedPart2Row1780Mark01, checkedPart2Row1780Mark02, checkedPart2Row1780Mark03, checkedPart2Row1780Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1780

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
