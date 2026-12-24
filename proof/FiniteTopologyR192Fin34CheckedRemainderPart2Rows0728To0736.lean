module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0728To0736
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0728Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0728 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0728 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0728Mark00]; decide +kernel

theorem checkedPart2Row0728Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0728 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0728 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0728Mark01]; decide +kernel

theorem checkedPart2Row0728Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0728 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0728 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0728Mark02]; decide +kernel

theorem checkedPart2Row0728Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0728 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0728 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0728Mark03]; decide +kernel

theorem checkedPart2Row0728Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0728 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0728 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0728Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0728 : indexedFinalGate seedPart2Row0728 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0728) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0728Mark00, checkedPart2Row0728Mark01, checkedPart2Row0728Mark02, checkedPart2Row0728Mark03, checkedPart2Row0728Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0728

theorem checkedPart2Row0729Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0729 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0729 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0729Mark00]; decide +kernel

theorem checkedPart2Row0729Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0729 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0729 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0729Mark01]; decide +kernel

theorem checkedPart2Row0729Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0729 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0729 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0729Mark02]; decide +kernel

theorem checkedPart2Row0729Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0729 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0729 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0729Mark03]; decide +kernel

theorem checkedPart2Row0729Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0729 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0729 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0729Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0729 : indexedFinalGate seedPart2Row0729 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0729) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0729Mark00, checkedPart2Row0729Mark01, checkedPart2Row0729Mark02, checkedPart2Row0729Mark03, checkedPart2Row0729Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0729

theorem checkedPart2Row0730Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0730 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0730 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0730Mark00]; decide +kernel

theorem checkedPart2Row0730Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0730 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0730 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0730Mark01]; decide +kernel

theorem checkedPart2Row0730Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0730 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0730 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0730Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0730 : indexedFinalGate seedPart2Row0730 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0730) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0730Mark00, checkedPart2Row0730Mark01, checkedPart2Row0730Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0730

theorem checkedPart2Row0731Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0731 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0731 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0731Mark00]; decide +kernel

theorem checkedPart2Row0731Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0731 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0731 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0731Mark01]; decide +kernel

theorem checkedPart2Row0731Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0731 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0731 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0731Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0731 : indexedFinalGate seedPart2Row0731 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0731) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0731Mark00, checkedPart2Row0731Mark01, checkedPart2Row0731Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0731

theorem checkedPart2Row0732Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0732 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0732 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0732Mark00]; decide +kernel

theorem checkedPart2Row0732Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0732 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0732 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0732Mark01]; decide +kernel

theorem checkedPart2Row0732Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0732 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0732 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0732Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0732 : indexedFinalGate seedPart2Row0732 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0732) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0732Mark00, checkedPart2Row0732Mark01, checkedPart2Row0732Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0732

theorem checkedPart2Row0733Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0733 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0733 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0733Mark00]; decide +kernel

theorem checkedPart2Row0733Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0733 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0733 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0733Mark01]; decide +kernel

theorem checkedPart2Row0733Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0733 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0733 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0733Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0733 : indexedFinalGate seedPart2Row0733 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0733) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0733Mark00, checkedPart2Row0733Mark01, checkedPart2Row0733Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0733

theorem checkedPart2Row0734Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0734 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0734 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0734Mark00]; decide +kernel

theorem checkedPart2Row0734Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0734 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0734 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0734Mark01]; decide +kernel

theorem checkedPart2Row0734Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0734 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0734 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0734Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0734 : indexedFinalGate seedPart2Row0734 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0734) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0734Mark00, checkedPart2Row0734Mark01, checkedPart2Row0734Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0734

theorem checkedPart2Row0735Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0735 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0735 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0735Mark00]; decide +kernel

theorem checkedPart2Row0735Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0735 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0735 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0735Mark01]; decide +kernel

theorem checkedPart2Row0735Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0735 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0735 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0735Mark02]; decide +kernel

theorem checkedPart2Row0735Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0735 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0735 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0735Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0735 : indexedFinalGate seedPart2Row0735 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0735) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0735Mark00, checkedPart2Row0735Mark01, checkedPart2Row0735Mark02, checkedPart2Row0735Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0735

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
