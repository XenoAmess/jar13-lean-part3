module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0632To0640
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0632Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0632 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0632 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0632Mark00]; decide +kernel

theorem checkedPart1Row0632Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0632 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0632 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0632Mark01]; decide +kernel

theorem checkedPart1Row0632Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0632 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0632 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0632Mark02]; decide +kernel

theorem checkedPart1Row0632Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0632 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0632 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0632Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0632 : indexedFinalGate seedPart1Row0632 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0632) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0632Mark00, checkedPart1Row0632Mark01, checkedPart1Row0632Mark02, checkedPart1Row0632Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0632

theorem checkedPart1Row0633Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0633 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0633 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0633Mark00]; decide +kernel

theorem checkedPart1Row0633Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0633 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0633 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0633Mark01]; decide +kernel

theorem checkedPart1Row0633Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0633 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0633 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0633Mark02]; decide +kernel

theorem checkedPart1Row0633Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0633 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0633 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0633Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0633 : indexedFinalGate seedPart1Row0633 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0633) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0633Mark00, checkedPart1Row0633Mark01, checkedPart1Row0633Mark02, checkedPart1Row0633Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0633

theorem checkedPart1Row0634Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0634 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0634 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0634Mark00]; decide +kernel

theorem checkedPart1Row0634Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0634 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0634 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0634Mark01]; decide +kernel

theorem checkedPart1Row0634Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0634 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0634 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0634Mark02]; decide +kernel

theorem checkedPart1Row0634Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0634 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0634 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0634Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0634 : indexedFinalGate seedPart1Row0634 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0634) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0634Mark00, checkedPart1Row0634Mark01, checkedPart1Row0634Mark02, checkedPart1Row0634Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0634

theorem checkedPart1Row0635Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0635 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0635 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0635Mark00]; decide +kernel

theorem checkedPart1Row0635Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0635 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0635 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0635Mark01]; decide +kernel

theorem checkedPart1Row0635Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0635 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0635 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0635Mark02]; decide +kernel

theorem checkedPart1Row0635Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0635 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0635 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0635Mark03]; decide +kernel

theorem checkedPart1Row0635Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0635 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0635 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0635Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0635 : indexedFinalGate seedPart1Row0635 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0635) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0635Mark00, checkedPart1Row0635Mark01, checkedPart1Row0635Mark02, checkedPart1Row0635Mark03, checkedPart1Row0635Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0635

theorem checkedPart1Row0636Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0636 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0636 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0636Mark00]; decide +kernel

theorem checkedPart1Row0636Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0636 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0636 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0636Mark01]; decide +kernel

theorem checkedPart1Row0636Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0636 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0636 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0636Mark02]; decide +kernel

theorem checkedPart1Row0636Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0636 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0636 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0636Mark03]; decide +kernel

theorem checkedPart1Row0636Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0636 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0636 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0636Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0636 : indexedFinalGate seedPart1Row0636 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0636) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0636Mark00, checkedPart1Row0636Mark01, checkedPart1Row0636Mark02, checkedPart1Row0636Mark03, checkedPart1Row0636Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0636

theorem checkedPart1Row0637Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0637 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0637 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0637Mark00]; decide +kernel

theorem checkedPart1Row0637Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0637 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0637 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0637Mark01]; decide +kernel

theorem checkedPart1Row0637Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0637 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0637 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0637Mark02]; decide +kernel

theorem checkedPart1Row0637Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0637 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0637 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0637Mark03]; decide +kernel

theorem checkedPart1Row0637Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0637 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0637 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0637Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0637 : indexedFinalGate seedPart1Row0637 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0637) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0637Mark00, checkedPart1Row0637Mark01, checkedPart1Row0637Mark02, checkedPart1Row0637Mark03, checkedPart1Row0637Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0637

theorem checkedPart1Row0638Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0638 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0638 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0638Mark00]; decide +kernel

theorem checkedPart1Row0638Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0638 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0638 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0638Mark01]; decide +kernel

theorem checkedPart1Row0638Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0638 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0638 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0638Mark02]; decide +kernel

theorem checkedPart1Row0638Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0638 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0638 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0638Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0638 : indexedFinalGate seedPart1Row0638 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0638) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0638Mark00, checkedPart1Row0638Mark01, checkedPart1Row0638Mark02, checkedPart1Row0638Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0638

theorem checkedPart1Row0639Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0639 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0639 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0639Mark00]; decide +kernel

theorem checkedPart1Row0639Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0639 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0639 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0639Mark01]; decide +kernel

theorem checkedPart1Row0639Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0639 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0639 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0639Mark02]; decide +kernel

theorem checkedPart1Row0639Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0639 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0639 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0639Mark03]; decide +kernel

theorem checkedPart1Row0639Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0639 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0639 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0639Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0639 : indexedFinalGate seedPart1Row0639 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0639) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0639Mark00, checkedPart1Row0639Mark01, checkedPart1Row0639Mark02, checkedPart1Row0639Mark03, checkedPart1Row0639Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0639

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
