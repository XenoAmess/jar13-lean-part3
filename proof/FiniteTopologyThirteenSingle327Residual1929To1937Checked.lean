module

public import FiniteTopologyThirteenSingle327Residual1929To1937Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1929Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1929 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1929 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1929Mark00]
  decide +kernel

theorem checkedPart2Row1929Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1929 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1929 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1929Mark01]
  decide +kernel

theorem checkedPart2Row1929Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1929 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1929 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1929Mark02]
  decide +kernel

theorem checkedPart2Row1929Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1929 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1929 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1929Mark03]
  decide +kernel

theorem checkedPart2Row1929Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1929 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1929 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1929Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1929 : indexedFinalGate seedPart2Row1929 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1929) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1929Mark00, checkedPart2Row1929Mark01, checkedPart2Row1929Mark02, checkedPart2Row1929Mark03, checkedPart2Row1929Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1929

theorem checkedPart2Row1930Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1930 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1930 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1930Mark00]
  decide +kernel

theorem checkedPart2Row1930Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1930 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1930 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1930Mark01]
  decide +kernel

theorem checkedPart2Row1930Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1930 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1930 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1930Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1930 : indexedFinalGate seedPart2Row1930 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1930) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1930Mark00, checkedPart2Row1930Mark01, checkedPart2Row1930Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1930

theorem checkedPart2Row1931Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1931 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1931 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1931Mark00]
  decide +kernel

theorem checkedPart2Row1931Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1931 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1931 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1931Mark01]
  decide +kernel

theorem checkedPart2Row1931Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1931 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1931 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1931Mark02]
  decide +kernel

theorem checkedPart2Row1931Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1931 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1931 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1931Mark03]
  decide +kernel

theorem checkedPart2Row1931Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1931 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1931 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1931Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1931 : indexedFinalGate seedPart2Row1931 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1931) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1931Mark00, checkedPart2Row1931Mark01, checkedPart2Row1931Mark02, checkedPart2Row1931Mark03, checkedPart2Row1931Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1931

theorem checkedPart2Row1932Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1932 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1932 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1932Mark00]
  decide +kernel

theorem checkedPart2Row1932Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1932 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1932 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1932Mark01]
  decide +kernel

theorem checkedPart2Row1932Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1932 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1932 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1932Mark02]
  decide +kernel

theorem checkedPart2Row1932Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1932 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1932 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1932Mark03]
  decide +kernel

theorem checkedPart2Row1932Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1932 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1932 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1932Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1932 : indexedFinalGate seedPart2Row1932 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1932) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1932Mark00, checkedPart2Row1932Mark01, checkedPart2Row1932Mark02, checkedPart2Row1932Mark03, checkedPart2Row1932Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1932

theorem checkedPart2Row1933Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1933 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1933 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1933Mark00]
  decide +kernel

theorem checkedPart2Row1933Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1933 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1933 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1933Mark01]
  decide +kernel

theorem checkedPart2Row1933Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1933 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1933 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1933Mark02]
  decide +kernel

theorem checkedPart2Row1933Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1933 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1933 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1933Mark03]
  decide +kernel

theorem checkedPart2Row1933Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1933 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1933 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1933Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1933 : indexedFinalGate seedPart2Row1933 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1933) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1933Mark00, checkedPart2Row1933Mark01, checkedPart2Row1933Mark02, checkedPart2Row1933Mark03, checkedPart2Row1933Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1933

theorem checkedPart2Row1934Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1934 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1934 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1934Mark01]
  decide +kernel

theorem checkedPart2Row1934Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1934 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1934 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1934Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1934 : indexedFinalGate seedPart2Row1934 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1934) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1934Mark01, checkedPart2Row1934Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1934

theorem checkedPart2Row1935Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1935 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1935 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1935Mark00]
  decide +kernel

theorem checkedPart2Row1935Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1935 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1935 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1935Mark01]
  decide +kernel

theorem checkedPart2Row1935Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1935 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1935 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1935Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1935 : indexedFinalGate seedPart2Row1935 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1935) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1935Mark00, checkedPart2Row1935Mark01, checkedPart2Row1935Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1935

theorem checkedPart2Row1936Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1936 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1936 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1936Mark00]
  decide +kernel

theorem checkedPart2Row1936Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1936 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1936 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1936Mark01]
  decide +kernel

theorem checkedPart2Row1936Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1936 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1936 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1936Mark02]
  decide +kernel

theorem checkedPart2Row1936Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1936 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1936 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1936Mark03]
  decide +kernel

theorem checkedPart2Row1936Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1936 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1936 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1936Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1936 : indexedFinalGate seedPart2Row1936 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1936) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1936Mark00, checkedPart2Row1936Mark01, checkedPart2Row1936Mark02, checkedPart2Row1936Mark03, checkedPart2Row1936Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1936

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
