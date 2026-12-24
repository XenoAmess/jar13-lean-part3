module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0768To0776
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0768Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0768 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0768 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0768Mark00]; decide +kernel

theorem checkedPart2Row0768Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0768 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0768 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0768Mark01]; decide +kernel

theorem checkedPart2Row0768Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0768 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0768 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0768Mark02]; decide +kernel

theorem checkedPart2Row0768Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0768 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0768 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0768Mark03]; decide +kernel

theorem checkedPart2Row0768Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0768 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0768 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0768Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0768 : indexedFinalGate seedPart2Row0768 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0768) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0768Mark00, checkedPart2Row0768Mark01, checkedPart2Row0768Mark02, checkedPart2Row0768Mark03, checkedPart2Row0768Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0768

theorem checkedPart2Row0769Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0769 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0769 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0769Mark00]; decide +kernel

theorem checkedPart2Row0769Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0769 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0769 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0769Mark01]; decide +kernel

theorem checkedPart2Row0769Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0769 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0769 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0769Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0769 : indexedFinalGate seedPart2Row0769 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0769) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0769Mark00, checkedPart2Row0769Mark01, checkedPart2Row0769Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0769

theorem checkedPart2Row0770Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0770 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0770 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0770Mark00]; decide +kernel

theorem checkedPart2Row0770Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0770 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0770 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0770Mark01]; decide +kernel

theorem checkedPart2Row0770Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0770 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0770 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0770Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0770 : indexedFinalGate seedPart2Row0770 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0770) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0770Mark00, checkedPart2Row0770Mark01, checkedPart2Row0770Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0770

theorem checkedPart2Row0771Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0771 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0771 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0771Mark00]; decide +kernel

theorem checkedPart2Row0771Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0771 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0771 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0771Mark01]; decide +kernel

theorem checkedPart2Row0771Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0771 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0771 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0771Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0771 : indexedFinalGate seedPart2Row0771 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0771) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0771Mark00, checkedPart2Row0771Mark01, checkedPart2Row0771Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0771

theorem checkedPart2Row0772Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0772 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0772 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0772Mark00]; decide +kernel

theorem checkedPart2Row0772Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0772 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0772 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0772Mark01]; decide +kernel

theorem checkedPart2Row0772Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0772 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0772 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0772Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0772 : indexedFinalGate seedPart2Row0772 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0772) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0772Mark00, checkedPart2Row0772Mark01, checkedPart2Row0772Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0772

theorem checkedPart2Row0773Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0773 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0773 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0773Mark00]; decide +kernel

theorem checkedPart2Row0773Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0773 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0773 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0773Mark01]; decide +kernel

theorem checkedPart2Row0773Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0773 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0773 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0773Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0773 : indexedFinalGate seedPart2Row0773 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0773) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0773Mark00, checkedPart2Row0773Mark01, checkedPart2Row0773Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0773

theorem checkedPart2Row0774Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0774 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0774 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0774Mark00]; decide +kernel

theorem checkedPart2Row0774Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0774 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0774 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0774Mark01]; decide +kernel

theorem checkedPart2Row0774Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0774 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0774 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0774Mark02]; decide +kernel

theorem checkedPart2Row0774Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0774 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0774 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0774Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0774 : indexedFinalGate seedPart2Row0774 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0774) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0774Mark00, checkedPart2Row0774Mark01, checkedPart2Row0774Mark02, checkedPart2Row0774Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0774

theorem checkedPart2Row0775Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0775 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0775 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0775Mark00]; decide +kernel

theorem checkedPart2Row0775Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0775 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0775 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0775Mark01]; decide +kernel

theorem checkedPart2Row0775Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0775 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0775 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0775Mark02]; decide +kernel

theorem checkedPart2Row0775Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0775 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0775 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0775Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0775 : indexedFinalGate seedPart2Row0775 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0775) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0775Mark00, checkedPart2Row0775Mark01, checkedPart2Row0775Mark02, checkedPart2Row0775Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0775

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
