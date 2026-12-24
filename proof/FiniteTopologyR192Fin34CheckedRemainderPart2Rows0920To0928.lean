module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0920To0928
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0920Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0920 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0920 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0920Mark00]; decide +kernel

theorem checkedPart2Row0920Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0920 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0920 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0920Mark01]; decide +kernel

theorem checkedPart2Row0920Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0920 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0920 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0920Mark02]; decide +kernel

theorem checkedPart2Row0920Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0920 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0920 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0920Mark03]; decide +kernel

theorem checkedPart2Row0920Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0920 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0920 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0920Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0920 : indexedFinalGate seedPart2Row0920 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0920) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0920Mark00, checkedPart2Row0920Mark01, checkedPart2Row0920Mark02, checkedPart2Row0920Mark03, checkedPart2Row0920Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0920

theorem checkedPart2Row0921Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0921 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0921 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0921Mark00]; decide +kernel

theorem checkedPart2Row0921Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0921 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0921 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0921Mark01]; decide +kernel

theorem checkedPart2Row0921Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0921 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0921 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0921Mark02]; decide +kernel

theorem checkedPart2Row0921Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0921 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0921 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0921Mark03]; decide +kernel

theorem checkedPart2Row0921Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0921 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0921 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0921Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0921 : indexedFinalGate seedPart2Row0921 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0921) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0921Mark00, checkedPart2Row0921Mark01, checkedPart2Row0921Mark02, checkedPart2Row0921Mark03, checkedPart2Row0921Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0921

theorem checkedPart2Row0922Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0922 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0922 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0922Mark00]; decide +kernel

theorem checkedPart2Row0922Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0922 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0922 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0922Mark01]; decide +kernel

theorem checkedPart2Row0922Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0922 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0922 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0922Mark02]; decide +kernel

theorem checkedPart2Row0922Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0922 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0922 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0922Mark03]; decide +kernel

theorem checkedPart2Row0922Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0922 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0922 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0922Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0922 : indexedFinalGate seedPart2Row0922 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0922) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0922Mark00, checkedPart2Row0922Mark01, checkedPart2Row0922Mark02, checkedPart2Row0922Mark03, checkedPart2Row0922Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0922

theorem checkedPart2Row0923Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0923 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0923 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0923Mark00]; decide +kernel

theorem checkedPart2Row0923Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0923 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0923 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0923Mark01]; decide +kernel

theorem checkedPart2Row0923Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0923 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0923 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0923Mark02]; decide +kernel

theorem checkedPart2Row0923Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0923 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0923 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0923Mark03]; decide +kernel

theorem checkedPart2Row0923Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0923 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0923 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0923Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0923 : indexedFinalGate seedPart2Row0923 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0923) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0923Mark00, checkedPart2Row0923Mark01, checkedPart2Row0923Mark02, checkedPart2Row0923Mark03, checkedPart2Row0923Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0923

theorem checkedPart2Row0924Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0924 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0924 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0924Mark00]; decide +kernel

theorem checkedPart2Row0924Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0924 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0924 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0924Mark01]; decide +kernel

theorem checkedPart2Row0924Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0924 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0924 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0924Mark02]; decide +kernel

theorem checkedPart2Row0924Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0924 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0924 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0924Mark03]; decide +kernel

theorem checkedPart2Row0924Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0924 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0924 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0924Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0924 : indexedFinalGate seedPart2Row0924 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0924) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0924Mark00, checkedPart2Row0924Mark01, checkedPart2Row0924Mark02, checkedPart2Row0924Mark03, checkedPart2Row0924Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0924

theorem checkedPart2Row0925Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0925 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0925 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0925Mark00]; decide +kernel

theorem checkedPart2Row0925Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0925 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0925 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0925Mark01]; decide +kernel

theorem checkedPart2Row0925Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0925 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0925 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0925Mark02]; decide +kernel

theorem checkedPart2Row0925Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0925 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0925 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0925Mark03]; decide +kernel

theorem checkedPart2Row0925Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0925 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0925 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0925Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0925 : indexedFinalGate seedPart2Row0925 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0925) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0925Mark00, checkedPart2Row0925Mark01, checkedPart2Row0925Mark02, checkedPart2Row0925Mark03, checkedPart2Row0925Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0925

theorem checkedPart2Row0926Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0926 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0926 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0926Mark00]; decide +kernel

theorem checkedPart2Row0926Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0926 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0926 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0926Mark01]; decide +kernel

theorem checkedPart2Row0926Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0926 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0926 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0926Mark02]; decide +kernel

theorem checkedPart2Row0926Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0926 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0926 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0926Mark03]; decide +kernel

theorem checkedPart2Row0926Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0926 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0926 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0926Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0926 : indexedFinalGate seedPart2Row0926 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0926) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0926Mark00, checkedPart2Row0926Mark01, checkedPart2Row0926Mark02, checkedPart2Row0926Mark03, checkedPart2Row0926Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0926

theorem checkedPart2Row0927Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0927 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0927 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0927Mark00]; decide +kernel

theorem checkedPart2Row0927Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0927 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0927 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0927Mark01]; decide +kernel

theorem checkedPart2Row0927Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0927 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0927 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0927Mark02]; decide +kernel

theorem checkedPart2Row0927Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0927 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0927 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0927Mark03]; decide +kernel

theorem checkedPart2Row0927Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0927 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0927 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0927Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0927 : indexedFinalGate seedPart2Row0927 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0927) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0927Mark00, checkedPart2Row0927Mark01, checkedPart2Row0927Mark02, checkedPart2Row0927Mark03, checkedPart2Row0927Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0927

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
