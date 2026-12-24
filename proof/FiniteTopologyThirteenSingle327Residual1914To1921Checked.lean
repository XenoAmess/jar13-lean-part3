module

public import FiniteTopologyThirteenSingle327Residual1914To1921Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1914Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1914 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1914 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1914Mark00]
  decide +kernel

theorem checkedPart2Row1914Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1914 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1914 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1914Mark01]
  decide +kernel

theorem checkedPart2Row1914Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1914 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1914 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1914Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1914 : indexedFinalGate seedPart2Row1914 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1914) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1914Mark00, checkedPart2Row1914Mark01, checkedPart2Row1914Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1914

theorem checkedPart2Row1915Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1915 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1915 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1915Mark00]
  decide +kernel

theorem checkedPart2Row1915Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1915 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1915 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1915Mark01]
  decide +kernel

theorem checkedPart2Row1915Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1915 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1915 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1915Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1915 : indexedFinalGate seedPart2Row1915 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1915) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1915Mark00, checkedPart2Row1915Mark01, checkedPart2Row1915Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1915

theorem checkedPart2Row1916Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1916 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1916 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1916Mark00]
  decide +kernel

theorem checkedPart2Row1916Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1916 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1916 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1916Mark01]
  decide +kernel

theorem checkedPart2Row1916Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1916 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1916 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1916Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1916 : indexedFinalGate seedPart2Row1916 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1916) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1916Mark00, checkedPart2Row1916Mark01, checkedPart2Row1916Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1916

theorem checkedPart2Row1917Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1917 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1917 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1917Mark00]
  decide +kernel

theorem checkedPart2Row1917Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1917 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1917 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1917Mark01]
  decide +kernel

theorem checkedPart2Row1917Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1917 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1917 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1917Mark02]
  decide +kernel

theorem checkedPart2Row1917Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1917 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1917 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1917Mark03]
  decide +kernel

theorem checkedPart2Row1917Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1917 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1917 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1917Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1917 : indexedFinalGate seedPart2Row1917 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1917) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1917Mark00, checkedPart2Row1917Mark01, checkedPart2Row1917Mark02, checkedPart2Row1917Mark03, checkedPart2Row1917Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1917

theorem checkedPart2Row1918Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1918 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1918 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1918Mark00]
  decide +kernel

theorem checkedPart2Row1918Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1918 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1918 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1918Mark01]
  decide +kernel

theorem checkedPart2Row1918Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1918 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1918 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1918Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1918 : indexedFinalGate seedPart2Row1918 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1918) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1918Mark00, checkedPart2Row1918Mark01, checkedPart2Row1918Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1918

theorem checkedPart2Row1919Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1919 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1919 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1919Mark00]
  decide +kernel

theorem checkedPart2Row1919Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1919 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1919 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1919Mark01]
  decide +kernel

theorem checkedPart2Row1919Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1919 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1919 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1919Mark02]
  decide +kernel

theorem checkedPart2Row1919Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1919 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1919 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1919Mark03]
  decide +kernel

theorem checkedPart2Row1919Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1919 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1919 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1919Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1919 : indexedFinalGate seedPart2Row1919 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1919) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1919Mark00, checkedPart2Row1919Mark01, checkedPart2Row1919Mark02, checkedPart2Row1919Mark03, checkedPart2Row1919Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1919

theorem checkedPart2Row1920Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1920 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1920 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1920Mark00]
  decide +kernel

theorem checkedPart2Row1920Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1920 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1920 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1920Mark01]
  decide +kernel

theorem checkedPart2Row1920Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1920 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1920 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1920Mark02]
  decide +kernel

theorem checkedPart2Row1920Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1920 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1920 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1920Mark03]
  decide +kernel

theorem checkedPart2Row1920Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1920 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1920 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1920Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1920 : indexedFinalGate seedPart2Row1920 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1920) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1920Mark00, checkedPart2Row1920Mark01, checkedPart2Row1920Mark02, checkedPart2Row1920Mark03, checkedPart2Row1920Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1920

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
