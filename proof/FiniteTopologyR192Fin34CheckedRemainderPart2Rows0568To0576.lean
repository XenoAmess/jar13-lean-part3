module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0568To0576
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0568Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0568 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0568 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0568Mark00]; decide +kernel

theorem checkedPart2Row0568Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0568 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0568 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0568Mark01]; decide +kernel

theorem checkedPart2Row0568Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0568 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0568 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0568Mark02]; decide +kernel

theorem checkedPart2Row0568Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0568 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0568 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0568Mark03]; decide +kernel

theorem checkedPart2Row0568Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0568 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0568 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0568Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0568 : indexedFinalGate seedPart2Row0568 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0568) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0568Mark00, checkedPart2Row0568Mark01, checkedPart2Row0568Mark02, checkedPart2Row0568Mark03, checkedPart2Row0568Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0568

theorem checkedPart2Row0569Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0569 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0569 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0569Mark01]; decide +kernel

theorem checkedPart2Row0569Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0569 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0569 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0569Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0569 : indexedFinalGate seedPart2Row0569 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0569) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0569Mark01, checkedPart2Row0569Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0569

theorem checkedPart2Row0570Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0570 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0570 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0570Mark00]; decide +kernel

theorem checkedPart2Row0570Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0570 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0570 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0570Mark01]; decide +kernel

theorem checkedPart2Row0570Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0570 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0570 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0570Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0570 : indexedFinalGate seedPart2Row0570 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0570) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0570Mark00, checkedPart2Row0570Mark01, checkedPart2Row0570Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0570

theorem checkedPart2Row0571Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0571 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0571 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0571Mark00]; decide +kernel

theorem checkedPart2Row0571Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0571 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0571 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0571Mark01]; decide +kernel

theorem checkedPart2Row0571Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0571 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0571 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0571Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0571 : indexedFinalGate seedPart2Row0571 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0571) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0571Mark00, checkedPart2Row0571Mark01, checkedPart2Row0571Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0571

theorem checkedPart2Row0572Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0572 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0572 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0572Mark00]; decide +kernel

theorem checkedPart2Row0572Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0572 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0572 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0572Mark01]; decide +kernel

theorem checkedPart2Row0572Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0572 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0572 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0572Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0572 : indexedFinalGate seedPart2Row0572 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0572) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0572Mark00, checkedPart2Row0572Mark01, checkedPart2Row0572Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0572

theorem checkedPart2Row0573Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0573 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0573 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0573Mark00]; decide +kernel

theorem checkedPart2Row0573Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0573 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0573 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0573Mark01]; decide +kernel

theorem checkedPart2Row0573Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0573 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0573 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0573Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0573 : indexedFinalGate seedPart2Row0573 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0573) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0573Mark00, checkedPart2Row0573Mark01, checkedPart2Row0573Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0573

theorem checkedPart2Row0574Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0574 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0574 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0574Mark00]; decide +kernel

theorem checkedPart2Row0574Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0574 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0574 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0574Mark01]; decide +kernel

theorem checkedPart2Row0574Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0574 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0574 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0574Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0574 : indexedFinalGate seedPart2Row0574 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0574) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0574Mark00, checkedPart2Row0574Mark01, checkedPart2Row0574Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0574

theorem checkedPart2Row0575Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0575 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0575 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0575Mark00]; decide +kernel

theorem checkedPart2Row0575Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0575 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0575 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0575Mark01]; decide +kernel

theorem checkedPart2Row0575Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0575 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0575 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0575Mark02]; decide +kernel

theorem checkedPart2Row0575Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0575 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0575 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0575Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0575 : indexedFinalGate seedPart2Row0575 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0575) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0575Mark00, checkedPart2Row0575Mark01, checkedPart2Row0575Mark02, checkedPart2Row0575Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0575

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
