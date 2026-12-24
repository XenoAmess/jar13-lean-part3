module

public import FiniteTopologyThirteenSingle327Residual1921To1929Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1921Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1921 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1921 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1921Mark00]
  decide +kernel

theorem checkedPart2Row1921Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1921 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1921 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1921Mark01]
  decide +kernel

theorem checkedPart2Row1921Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1921 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1921 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1921Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1921 : indexedFinalGate seedPart2Row1921 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1921) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1921Mark00, checkedPart2Row1921Mark01, checkedPart2Row1921Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1921

theorem checkedPart2Row1922Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1922 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1922 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1922Mark00]
  decide +kernel

theorem checkedPart2Row1922Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1922 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1922 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1922Mark01]
  decide +kernel

theorem checkedPart2Row1922Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1922 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1922 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1922Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1922 : indexedFinalGate seedPart2Row1922 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1922) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1922Mark00, checkedPart2Row1922Mark01, checkedPart2Row1922Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1922

theorem checkedPart2Row1923Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1923 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1923 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1923Mark00]
  decide +kernel

theorem checkedPart2Row1923Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1923 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1923 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1923Mark01]
  decide +kernel

theorem checkedPart2Row1923Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1923 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1923 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1923Mark02]
  decide +kernel

theorem checkedPart2Row1923Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1923 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1923 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1923Mark03]
  decide +kernel

theorem checkedPart2Row1923Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1923 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1923 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1923Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1923 : indexedFinalGate seedPart2Row1923 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1923) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1923Mark00, checkedPart2Row1923Mark01, checkedPart2Row1923Mark02, checkedPart2Row1923Mark03, checkedPart2Row1923Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1923

theorem checkedPart2Row1924Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1924 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1924 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1924Mark00]
  decide +kernel

theorem checkedPart2Row1924Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1924 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1924 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1924Mark01]
  decide +kernel

theorem checkedPart2Row1924Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1924 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1924 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1924Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1924 : indexedFinalGate seedPart2Row1924 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1924) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1924Mark00, checkedPart2Row1924Mark01, checkedPart2Row1924Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1924

theorem checkedPart2Row1925Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1925 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1925 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1925Mark00]
  decide +kernel

theorem checkedPart2Row1925Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1925 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1925 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1925Mark01]
  decide +kernel

theorem checkedPart2Row1925Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1925 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1925 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1925Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1925 : indexedFinalGate seedPart2Row1925 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1925) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1925Mark00, checkedPart2Row1925Mark01, checkedPart2Row1925Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1925

theorem checkedPart2Row1926Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1926 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1926 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1926Mark00]
  decide +kernel

theorem checkedPart2Row1926Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1926 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1926 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1926Mark01]
  decide +kernel

theorem checkedPart2Row1926Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1926 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1926 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1926Mark02]
  decide +kernel

theorem checkedPart2Row1926Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1926 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1926 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1926Mark03]
  decide +kernel

theorem checkedPart2Row1926Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1926 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1926 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1926Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1926 : indexedFinalGate seedPart2Row1926 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1926) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1926Mark00, checkedPart2Row1926Mark01, checkedPart2Row1926Mark02, checkedPart2Row1926Mark03, checkedPart2Row1926Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1926

theorem checkedPart2Row1927Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1927 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1927 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1927Mark00]
  decide +kernel

theorem checkedPart2Row1927Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1927 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1927 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1927Mark01]
  decide +kernel

theorem checkedPart2Row1927Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1927 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1927 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1927Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1927 : indexedFinalGate seedPart2Row1927 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1927) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1927Mark00, checkedPart2Row1927Mark01, checkedPart2Row1927Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1927

theorem checkedPart2Row1928Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1928 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1928 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1928Mark00]
  decide +kernel

theorem checkedPart2Row1928Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1928 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1928 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1928Mark01]
  decide +kernel

theorem checkedPart2Row1928Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1928 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1928 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1928Mark02]
  decide +kernel

theorem checkedPart2Row1928Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1928 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1928 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1928Mark03]
  decide +kernel

theorem checkedPart2Row1928Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1928 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1928 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1928Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1928 : indexedFinalGate seedPart2Row1928 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1928) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1928Mark00, checkedPart2Row1928Mark01, checkedPart2Row1928Mark02, checkedPart2Row1928Mark03, checkedPart2Row1928Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1928

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
