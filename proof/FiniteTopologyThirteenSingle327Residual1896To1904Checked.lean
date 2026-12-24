module

public import FiniteTopologyThirteenSingle327Residual1896To1904Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1896Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1896 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1896 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1896Mark00]
  decide +kernel

theorem checkedPart2Row1896Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1896 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1896 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1896Mark01]
  decide +kernel

theorem checkedPart2Row1896Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1896 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1896 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1896Mark02]
  decide +kernel

theorem checkedPart2Row1896Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1896 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1896 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1896Mark03]
  decide +kernel

theorem checkedPart2Row1896Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1896 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1896 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1896Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1896 : indexedFinalGate seedPart2Row1896 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1896) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1896Mark00, checkedPart2Row1896Mark01, checkedPart2Row1896Mark02, checkedPart2Row1896Mark03, checkedPart2Row1896Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1896

theorem checkedPart2Row1897Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1897 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1897 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1897Mark00]
  decide +kernel

theorem checkedPart2Row1897Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1897 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1897 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1897Mark01]
  decide +kernel

theorem checkedPart2Row1897Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1897 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1897 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1897Mark02]
  decide +kernel

theorem checkedPart2Row1897Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1897 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1897 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1897Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1897 : indexedFinalGate seedPart2Row1897 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1897) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1897Mark00, checkedPart2Row1897Mark01, checkedPart2Row1897Mark02, checkedPart2Row1897Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1897

theorem checkedPart2Row1898Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1898 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1898 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1898Mark00]
  decide +kernel

theorem checkedPart2Row1898Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1898 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1898 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1898Mark01]
  decide +kernel

theorem checkedPart2Row1898Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1898 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1898 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1898Mark02]
  decide +kernel

theorem checkedPart2Row1898Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1898 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1898 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1898Mark03]
  decide +kernel

theorem checkedPart2Row1898Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1898 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1898 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1898Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1898 : indexedFinalGate seedPart2Row1898 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1898) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1898Mark00, checkedPart2Row1898Mark01, checkedPart2Row1898Mark02, checkedPart2Row1898Mark03, checkedPart2Row1898Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1898

theorem checkedPart2Row1899Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1899 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1899 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1899Mark00]
  decide +kernel

theorem checkedPart2Row1899Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1899 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1899 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1899Mark01]
  decide +kernel

theorem checkedPart2Row1899Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1899 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1899 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1899Mark02]
  decide +kernel

theorem checkedPart2Row1899Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1899 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1899 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1899Mark03]
  decide +kernel

theorem checkedPart2Row1899Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1899 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1899 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1899Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1899 : indexedFinalGate seedPart2Row1899 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1899) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1899Mark00, checkedPart2Row1899Mark01, checkedPart2Row1899Mark02, checkedPart2Row1899Mark03, checkedPart2Row1899Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1899

theorem checkedPart2Row1900Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1900 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1900 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1900Mark00]
  decide +kernel

theorem checkedPart2Row1900Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1900 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1900 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1900Mark01]
  decide +kernel

theorem checkedPart2Row1900Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1900 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1900 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1900Mark02]
  decide +kernel

theorem checkedPart2Row1900Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1900 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1900 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1900Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1900 : indexedFinalGate seedPart2Row1900 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1900) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1900Mark00, checkedPart2Row1900Mark01, checkedPart2Row1900Mark02, checkedPart2Row1900Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1900

theorem checkedPart2Row1901Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1901 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1901 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1901Mark00]
  decide +kernel

theorem checkedPart2Row1901Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1901 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1901 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1901Mark01]
  decide +kernel

theorem checkedPart2Row1901Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1901 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1901 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1901Mark02]
  decide +kernel

theorem checkedPart2Row1901Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1901 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1901 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1901Mark03]
  decide +kernel

theorem checkedPart2Row1901Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1901 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1901 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1901Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1901 : indexedFinalGate seedPart2Row1901 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1901) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1901Mark00, checkedPart2Row1901Mark01, checkedPart2Row1901Mark02, checkedPart2Row1901Mark03, checkedPart2Row1901Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1901

theorem checkedPart2Row1902Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1902 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1902 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1902Mark00]
  decide +kernel

theorem checkedPart2Row1902Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1902 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1902 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1902Mark01]
  decide +kernel

theorem checkedPart2Row1902Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1902 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1902 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1902Mark02]
  decide +kernel

theorem checkedPart2Row1902Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1902 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1902 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1902Mark03]
  decide +kernel

theorem checkedPart2Row1902Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1902 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1902 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1902Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1902 : indexedFinalGate seedPart2Row1902 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1902) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1902Mark00, checkedPart2Row1902Mark01, checkedPart2Row1902Mark02, checkedPart2Row1902Mark03, checkedPart2Row1902Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1902

theorem checkedPart2Row1903Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1903 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1903 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1903Mark00]
  decide +kernel

theorem checkedPart2Row1903Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1903 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1903 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1903Mark01]
  decide +kernel

theorem checkedPart2Row1903Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1903 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1903 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1903Mark02]
  decide +kernel

theorem checkedPart2Row1903Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1903 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1903 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1903Mark03]
  decide +kernel

theorem checkedPart2Row1903Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1903 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1903 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1903Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1903 : indexedFinalGate seedPart2Row1903 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1903) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1903Mark00, checkedPart2Row1903Mark01, checkedPart2Row1903Mark02, checkedPart2Row1903Mark03, checkedPart2Row1903Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1903

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
