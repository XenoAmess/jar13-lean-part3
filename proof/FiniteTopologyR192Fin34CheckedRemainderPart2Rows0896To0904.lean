module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0896To0904
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0896Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0896 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0896 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0896Mark00]; decide +kernel

theorem checkedPart2Row0896Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0896 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0896 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0896Mark01]; decide +kernel

theorem checkedPart2Row0896Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0896 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0896 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0896Mark02]; decide +kernel

theorem checkedPart2Row0896Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0896 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0896 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0896Mark03]; decide +kernel

theorem checkedPart2Row0896Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0896 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0896 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0896Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0896 : indexedFinalGate seedPart2Row0896 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0896) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0896Mark00, checkedPart2Row0896Mark01, checkedPart2Row0896Mark02, checkedPart2Row0896Mark03, checkedPart2Row0896Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0896

theorem checkedPart2Row0897Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0897 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0897 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0897Mark00]; decide +kernel

theorem checkedPart2Row0897Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0897 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0897 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0897Mark01]; decide +kernel

theorem checkedPart2Row0897Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0897 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0897 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0897Mark02]; decide +kernel

theorem checkedPart2Row0897Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0897 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0897 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0897Mark03]; decide +kernel

theorem checkedPart2Row0897Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0897 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0897 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0897Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0897 : indexedFinalGate seedPart2Row0897 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0897) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0897Mark00, checkedPart2Row0897Mark01, checkedPart2Row0897Mark02, checkedPart2Row0897Mark03, checkedPart2Row0897Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0897

theorem checkedPart2Row0898Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0898 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0898 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0898Mark00]; decide +kernel

theorem checkedPart2Row0898Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0898 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0898 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0898Mark01]; decide +kernel

theorem checkedPart2Row0898Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0898 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0898 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0898Mark02]; decide +kernel

theorem checkedPart2Row0898Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0898 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0898 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0898Mark03]; decide +kernel

theorem checkedPart2Row0898Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0898 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0898 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0898Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0898 : indexedFinalGate seedPart2Row0898 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0898) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0898Mark00, checkedPart2Row0898Mark01, checkedPart2Row0898Mark02, checkedPart2Row0898Mark03, checkedPart2Row0898Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0898

theorem checkedPart2Row0899Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0899 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0899 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0899Mark00]; decide +kernel

theorem checkedPart2Row0899Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0899 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0899 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0899Mark01]; decide +kernel

theorem checkedPart2Row0899Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0899 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0899 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0899Mark02]; decide +kernel

theorem checkedPart2Row0899Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0899 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0899 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0899Mark03]; decide +kernel

theorem checkedPart2Row0899Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0899 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0899 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0899Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0899 : indexedFinalGate seedPart2Row0899 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0899) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0899Mark00, checkedPart2Row0899Mark01, checkedPart2Row0899Mark02, checkedPart2Row0899Mark03, checkedPart2Row0899Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0899

theorem checkedPart2Row0900Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0900 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0900 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0900Mark00]; decide +kernel

theorem checkedPart2Row0900Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0900 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0900 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0900Mark01]; decide +kernel

theorem checkedPart2Row0900Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0900 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0900 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0900Mark02]; decide +kernel

theorem checkedPart2Row0900Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0900 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0900 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0900Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0900 : indexedFinalGate seedPart2Row0900 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0900) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0900Mark00, checkedPart2Row0900Mark01, checkedPart2Row0900Mark02, checkedPart2Row0900Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0900

theorem checkedPart2Row0901Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0901 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0901 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0901Mark00]; decide +kernel

theorem checkedPart2Row0901Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0901 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0901 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0901Mark01]; decide +kernel

theorem checkedPart2Row0901Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0901 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0901 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0901Mark02]; decide +kernel

theorem checkedPart2Row0901Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0901 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0901 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0901Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0901 : indexedFinalGate seedPart2Row0901 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0901) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0901Mark00, checkedPart2Row0901Mark01, checkedPart2Row0901Mark02, checkedPart2Row0901Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0901

theorem checkedPart2Row0902Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0902 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0902 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0902Mark00]; decide +kernel

theorem checkedPart2Row0902Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0902 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0902 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0902Mark01]; decide +kernel

theorem checkedPart2Row0902Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0902 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0902 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0902Mark02]; decide +kernel

theorem checkedPart2Row0902Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0902 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0902 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0902Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0902 : indexedFinalGate seedPart2Row0902 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0902) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0902Mark00, checkedPart2Row0902Mark01, checkedPart2Row0902Mark02, checkedPart2Row0902Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0902

theorem checkedPart2Row0903Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0903 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0903 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0903Mark00]; decide +kernel

theorem checkedPart2Row0903Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0903 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0903 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0903Mark01]; decide +kernel

theorem checkedPart2Row0903Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0903 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0903 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0903Mark02]; decide +kernel

theorem checkedPart2Row0903Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0903 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0903 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0903Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0903 : indexedFinalGate seedPart2Row0903 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0903) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0903Mark00, checkedPart2Row0903Mark01, checkedPart2Row0903Mark02, checkedPart2Row0903Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0903

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
