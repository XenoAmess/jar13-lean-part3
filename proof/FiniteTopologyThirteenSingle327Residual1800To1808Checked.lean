module

public import FiniteTopologyThirteenSingle327Residual1800To1808Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1800Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1800 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1800 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1800Mark00]
  decide +kernel

theorem checkedPart2Row1800Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1800 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1800 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1800Mark01]
  decide +kernel

theorem checkedPart2Row1800Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1800 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1800 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1800Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1800 : indexedFinalGate seedPart2Row1800 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1800) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1800Mark00, checkedPart2Row1800Mark01, checkedPart2Row1800Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1800

theorem checkedPart2Row1801Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1801 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1801 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1801Mark00]
  decide +kernel

theorem checkedPart2Row1801Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1801 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1801 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1801Mark01]
  decide +kernel

theorem checkedPart2Row1801Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1801 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1801 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1801Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1801 : indexedFinalGate seedPart2Row1801 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1801) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1801Mark00, checkedPart2Row1801Mark01, checkedPart2Row1801Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1801

theorem checkedPart2Row1802Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1802 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1802 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1802Mark00]
  decide +kernel

theorem checkedPart2Row1802Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1802 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1802 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1802Mark01]
  decide +kernel

theorem checkedPart2Row1802Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1802 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1802 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1802Mark02]
  decide +kernel

theorem checkedPart2Row1802Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1802 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1802 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1802Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1802 : indexedFinalGate seedPart2Row1802 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1802) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1802Mark00, checkedPart2Row1802Mark01, checkedPart2Row1802Mark02, checkedPart2Row1802Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1802

theorem checkedPart2Row1803Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1803 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1803 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1803Mark00]
  decide +kernel

theorem checkedPart2Row1803Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1803 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1803 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1803Mark01]
  decide +kernel

theorem checkedPart2Row1803Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1803 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1803 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1803Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1803 : indexedFinalGate seedPart2Row1803 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1803) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1803Mark00, checkedPart2Row1803Mark01, checkedPart2Row1803Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1803

theorem checkedPart2Row1804Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1804 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1804 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1804Mark00]
  decide +kernel

theorem checkedPart2Row1804Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1804 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1804 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1804Mark01]
  decide +kernel

theorem checkedPart2Row1804Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1804 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1804 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1804Mark02]
  decide +kernel

theorem checkedPart2Row1804Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1804 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1804 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1804Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1804 : indexedFinalGate seedPart2Row1804 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1804) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1804Mark00, checkedPart2Row1804Mark01, checkedPart2Row1804Mark02, checkedPart2Row1804Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1804

theorem checkedPart2Row1805Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1805 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1805 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1805Mark00]
  decide +kernel

theorem checkedPart2Row1805Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1805 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1805 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1805Mark01]
  decide +kernel

theorem checkedPart2Row1805Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1805 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1805 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1805Mark02]
  decide +kernel

theorem checkedPart2Row1805Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1805 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1805 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1805Mark03]
  decide +kernel

theorem checkedPart2Row1805Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1805 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1805 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1805Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1805 : indexedFinalGate seedPart2Row1805 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1805) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1805Mark00, checkedPart2Row1805Mark01, checkedPart2Row1805Mark02, checkedPart2Row1805Mark03, checkedPart2Row1805Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1805

theorem checkedPart2Row1806Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1806 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1806 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1806Mark00]
  decide +kernel

theorem checkedPart2Row1806Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1806 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1806 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1806Mark01]
  decide +kernel

theorem checkedPart2Row1806Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1806 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1806 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1806Mark02]
  decide +kernel

theorem checkedPart2Row1806Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1806 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1806 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1806Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1806 : indexedFinalGate seedPart2Row1806 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1806) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1806Mark00, checkedPart2Row1806Mark01, checkedPart2Row1806Mark02, checkedPart2Row1806Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1806

theorem checkedPart2Row1807Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1807 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1807 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1807Mark00]
  decide +kernel

theorem checkedPart2Row1807Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1807 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1807 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1807Mark01]
  decide +kernel

theorem checkedPart2Row1807Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1807 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1807 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1807Mark02]
  decide +kernel

theorem checkedPart2Row1807Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1807 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1807 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1807Mark03]
  decide +kernel

theorem checkedPart2Row1807Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1807 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1807 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1807Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1807 : indexedFinalGate seedPart2Row1807 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1807) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1807Mark00, checkedPart2Row1807Mark01, checkedPart2Row1807Mark02, checkedPart2Row1807Mark03, checkedPart2Row1807Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1807

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
