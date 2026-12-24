module

public import FiniteTopologyThirteenSingle327Residual1904To1912Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1904Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1904 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1904 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1904Mark00]
  decide +kernel

theorem checkedPart2Row1904Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1904 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1904 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1904Mark01]
  decide +kernel

theorem checkedPart2Row1904Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1904 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1904 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1904Mark02]
  decide +kernel

theorem checkedPart2Row1904Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1904 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1904 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1904Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1904 : indexedFinalGate seedPart2Row1904 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1904) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1904Mark00, checkedPart2Row1904Mark01, checkedPart2Row1904Mark02, checkedPart2Row1904Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1904

theorem checkedPart2Row1905Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1905 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1905 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1905Mark00]
  decide +kernel

theorem checkedPart2Row1905Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1905 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1905 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1905Mark01]
  decide +kernel

theorem checkedPart2Row1905Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1905 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1905 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1905Mark02]
  decide +kernel

theorem checkedPart2Row1905Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1905 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1905 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1905Mark03]
  decide +kernel

theorem checkedPart2Row1905Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1905 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1905 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1905Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1905 : indexedFinalGate seedPart2Row1905 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1905) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1905Mark00, checkedPart2Row1905Mark01, checkedPart2Row1905Mark02, checkedPart2Row1905Mark03, checkedPart2Row1905Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1905

theorem checkedPart2Row1906Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1906 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1906 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1906Mark00]
  decide +kernel

theorem checkedPart2Row1906Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1906 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1906 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1906Mark01]
  decide +kernel

theorem checkedPart2Row1906Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1906 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1906 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1906Mark02]
  decide +kernel

theorem checkedPart2Row1906Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1906 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1906 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1906Mark03]
  decide +kernel

theorem checkedPart2Row1906Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1906 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1906 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1906Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1906 : indexedFinalGate seedPart2Row1906 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1906) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1906Mark00, checkedPart2Row1906Mark01, checkedPart2Row1906Mark02, checkedPart2Row1906Mark03, checkedPart2Row1906Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1906

theorem checkedPart2Row1907Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1907 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1907 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1907Mark00]
  decide +kernel

theorem checkedPart2Row1907Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1907 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1907 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1907Mark01]
  decide +kernel

theorem checkedPart2Row1907Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1907 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1907 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1907Mark02]
  decide +kernel

theorem checkedPart2Row1907Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1907 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1907 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1907Mark03]
  decide +kernel

theorem checkedPart2Row1907Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1907 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1907 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1907Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1907 : indexedFinalGate seedPart2Row1907 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1907) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1907Mark00, checkedPart2Row1907Mark01, checkedPart2Row1907Mark02, checkedPart2Row1907Mark03, checkedPart2Row1907Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1907

theorem checkedPart2Row1908Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1908 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1908 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1908Mark00]
  decide +kernel

theorem checkedPart2Row1908Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1908 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1908 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1908Mark01]
  decide +kernel

theorem checkedPart2Row1908Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1908 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1908 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1908Mark02]
  decide +kernel

theorem checkedPart2Row1908Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1908 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1908 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1908Mark03]
  decide +kernel

theorem checkedPart2Row1908Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1908 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1908 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1908Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1908 : indexedFinalGate seedPart2Row1908 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1908) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1908Mark00, checkedPart2Row1908Mark01, checkedPart2Row1908Mark02, checkedPart2Row1908Mark03, checkedPart2Row1908Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1908

theorem checkedPart2Row1909Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1909 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1909 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1909Mark00]
  decide +kernel

theorem checkedPart2Row1909Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1909 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1909 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1909Mark01]
  decide +kernel

theorem checkedPart2Row1909Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1909 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1909 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1909Mark02]
  decide +kernel

theorem checkedPart2Row1909Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1909 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1909 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1909Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1909 : indexedFinalGate seedPart2Row1909 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1909) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1909Mark00, checkedPart2Row1909Mark01, checkedPart2Row1909Mark02, checkedPart2Row1909Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1909

theorem checkedPart2Row1910Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1910 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1910 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1910Mark00]
  decide +kernel

theorem checkedPart2Row1910Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1910 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1910 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1910Mark01]
  decide +kernel

theorem checkedPart2Row1910Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1910 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1910 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1910Mark02]
  decide +kernel

theorem checkedPart2Row1910Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1910 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1910 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1910Mark03]
  decide +kernel

theorem checkedPart2Row1910Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1910 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1910 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1910Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1910 : indexedFinalGate seedPart2Row1910 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1910) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1910Mark00, checkedPart2Row1910Mark01, checkedPart2Row1910Mark02, checkedPart2Row1910Mark03, checkedPart2Row1910Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1910

theorem checkedPart2Row1911Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1911 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1911 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1911Mark00]
  decide +kernel

theorem checkedPart2Row1911Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1911 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1911 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1911Mark01]
  decide +kernel

theorem checkedPart2Row1911Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1911 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1911 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1911Mark02]
  decide +kernel

theorem checkedPart2Row1911Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1911 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1911 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1911Mark03]
  decide +kernel

theorem checkedPart2Row1911Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1911 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1911 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1911Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1911 : indexedFinalGate seedPart2Row1911 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1911) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1911Mark00, checkedPart2Row1911Mark01, checkedPart2Row1911Mark02, checkedPart2Row1911Mark03, checkedPart2Row1911Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1911

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
