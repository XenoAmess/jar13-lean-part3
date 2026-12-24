module

public import FiniteTopologyThirteenSingle327Residual1945To1953Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1945Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1945 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1945 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1945Mark00]
  decide +kernel

theorem checkedPart2Row1945Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1945 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1945 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1945Mark01]
  decide +kernel

theorem checkedPart2Row1945Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1945 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1945 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1945Mark02]
  decide +kernel

theorem checkedPart2Row1945Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1945 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1945 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1945Mark03]
  decide +kernel

theorem checkedPart2Row1945Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1945 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1945 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1945Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1945 : indexedFinalGate seedPart2Row1945 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1945) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1945Mark00, checkedPart2Row1945Mark01, checkedPart2Row1945Mark02, checkedPart2Row1945Mark03, checkedPart2Row1945Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1945

theorem checkedPart2Row1946Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1946 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1946 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1946Mark00]
  decide +kernel

theorem checkedPart2Row1946Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1946 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1946 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1946Mark01]
  decide +kernel

theorem checkedPart2Row1946Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1946 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1946 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1946Mark02]
  decide +kernel

theorem checkedPart2Row1946Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1946 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1946 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1946Mark03]
  decide +kernel

theorem checkedPart2Row1946Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1946 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1946 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1946Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1946 : indexedFinalGate seedPart2Row1946 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1946) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1946Mark00, checkedPart2Row1946Mark01, checkedPart2Row1946Mark02, checkedPart2Row1946Mark03, checkedPart2Row1946Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1946

theorem checkedPart2Row1947Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1947 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1947 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1947Mark00]
  decide +kernel

theorem checkedPart2Row1947Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1947 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1947 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1947Mark01]
  decide +kernel

theorem checkedPart2Row1947Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1947 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1947 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1947Mark02]
  decide +kernel

theorem checkedPart2Row1947Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1947 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1947 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1947Mark03]
  decide +kernel

theorem checkedPart2Row1947Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1947 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1947 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1947Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1947 : indexedFinalGate seedPart2Row1947 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1947) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1947Mark00, checkedPart2Row1947Mark01, checkedPart2Row1947Mark02, checkedPart2Row1947Mark03, checkedPart2Row1947Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1947

theorem checkedPart2Row1948Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1948 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1948 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1948Mark00]
  decide +kernel

theorem checkedPart2Row1948Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1948 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1948 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1948Mark01]
  decide +kernel

theorem checkedPart2Row1948Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1948 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1948 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1948Mark02]
  decide +kernel

theorem checkedPart2Row1948Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1948 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1948 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1948Mark03]
  decide +kernel

theorem checkedPart2Row1948Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1948 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1948 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1948Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1948 : indexedFinalGate seedPart2Row1948 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1948) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1948Mark00, checkedPart2Row1948Mark01, checkedPart2Row1948Mark02, checkedPart2Row1948Mark03, checkedPart2Row1948Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1948

theorem checkedPart2Row1949Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1949 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1949 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1949Mark00]
  decide +kernel

theorem checkedPart2Row1949Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1949 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1949 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1949Mark01]
  decide +kernel

theorem checkedPart2Row1949Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1949 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1949 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1949Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1949 : indexedFinalGate seedPart2Row1949 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1949) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1949Mark00, checkedPart2Row1949Mark01, checkedPart2Row1949Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1949

theorem checkedPart2Row1950Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1950 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1950 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1950Mark00]
  decide +kernel

theorem checkedPart2Row1950Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1950 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1950 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1950Mark01]
  decide +kernel

theorem checkedPart2Row1950Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1950 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1950 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1950Mark02]
  decide +kernel

theorem checkedPart2Row1950Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1950 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1950 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1950Mark03]
  decide +kernel

theorem checkedPart2Row1950Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1950 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1950 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1950Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1950 : indexedFinalGate seedPart2Row1950 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1950) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1950Mark00, checkedPart2Row1950Mark01, checkedPart2Row1950Mark02, checkedPart2Row1950Mark03, checkedPart2Row1950Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1950

theorem checkedPart2Row1951Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1951 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1951 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1951Mark00]
  decide +kernel

theorem checkedPart2Row1951Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1951 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1951 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1951Mark01]
  decide +kernel

theorem checkedPart2Row1951Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1951 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1951 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1951Mark02]
  decide +kernel

theorem checkedPart2Row1951Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1951 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1951 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1951Mark03]
  decide +kernel

theorem checkedPart2Row1951Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1951 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1951 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1951Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1951 : indexedFinalGate seedPart2Row1951 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1951) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1951Mark00, checkedPart2Row1951Mark01, checkedPart2Row1951Mark02, checkedPart2Row1951Mark03, checkedPart2Row1951Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1951

theorem checkedPart2Row1952Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1952 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1952 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1952Mark00]
  decide +kernel

theorem checkedPart2Row1952Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1952 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1952 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1952Mark01]
  decide +kernel

theorem checkedPart2Row1952Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1952 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1952 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1952Mark02]
  decide +kernel

theorem checkedPart2Row1952Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1952 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1952 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1952Mark03]
  decide +kernel

theorem checkedPart2Row1952Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1952 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1952 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1952Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1952 : indexedFinalGate seedPart2Row1952 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1952) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1952Mark00, checkedPart2Row1952Mark01, checkedPart2Row1952Mark02, checkedPart2Row1952Mark03, checkedPart2Row1952Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1952

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
