module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0568To0576
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0568Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0568 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0568 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0568Mark00]; decide +kernel

theorem checkedPart1Row0568Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0568 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0568 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0568Mark01]; decide +kernel

theorem checkedPart1Row0568Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0568 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0568 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0568Mark02]; decide +kernel

theorem checkedPart1Row0568Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0568 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0568 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0568Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0568 : indexedFinalGate seedPart1Row0568 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0568) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0568Mark00, checkedPart1Row0568Mark01, checkedPart1Row0568Mark02, checkedPart1Row0568Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0568

theorem checkedPart1Row0569Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0569 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0569 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0569Mark00]; decide +kernel

theorem checkedPart1Row0569Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0569 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0569 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0569Mark01]; decide +kernel

theorem checkedPart1Row0569Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0569 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0569 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0569Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0569 : indexedFinalGate seedPart1Row0569 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0569) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0569Mark00, checkedPart1Row0569Mark01, checkedPart1Row0569Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0569

theorem checkedPart1Row0570Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0570 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0570 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0570Mark00]; decide +kernel

theorem checkedPart1Row0570Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0570 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0570 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0570Mark01]; decide +kernel

theorem checkedPart1Row0570Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0570 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0570 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0570Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0570 : indexedFinalGate seedPart1Row0570 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0570) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0570Mark00, checkedPart1Row0570Mark01, checkedPart1Row0570Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0570

theorem checkedPart1Row0571Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0571 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0571 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0571Mark00]; decide +kernel

theorem checkedPart1Row0571Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0571 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0571 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0571Mark01]; decide +kernel

theorem checkedPart1Row0571Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0571 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0571 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0571Mark02]; decide +kernel

theorem checkedPart1Row0571Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0571 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0571 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0571Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0571 : indexedFinalGate seedPart1Row0571 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0571) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0571Mark00, checkedPart1Row0571Mark01, checkedPart1Row0571Mark02, checkedPart1Row0571Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0571

theorem checkedPart1Row0572Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0572 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0572 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0572Mark00]; decide +kernel

theorem checkedPart1Row0572Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0572 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0572 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0572Mark01]; decide +kernel

theorem checkedPart1Row0572Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0572 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0572 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0572Mark02]; decide +kernel

theorem checkedPart1Row0572Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0572 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0572 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0572Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0572 : indexedFinalGate seedPart1Row0572 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0572) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0572Mark00, checkedPart1Row0572Mark01, checkedPart1Row0572Mark02, checkedPart1Row0572Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0572

theorem checkedPart1Row0573Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0573 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0573 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0573Mark00]; decide +kernel

theorem checkedPart1Row0573Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0573 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0573 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0573Mark01]; decide +kernel

theorem checkedPart1Row0573Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0573 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0573 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0573Mark02]; decide +kernel

theorem checkedPart1Row0573Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0573 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0573 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0573Mark03]; decide +kernel

theorem checkedPart1Row0573Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0573 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0573 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0573Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0573 : indexedFinalGate seedPart1Row0573 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0573) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0573Mark00, checkedPart1Row0573Mark01, checkedPart1Row0573Mark02, checkedPart1Row0573Mark03, checkedPart1Row0573Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0573

theorem checkedPart1Row0574Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0574 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0574 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0574Mark00]; decide +kernel

theorem checkedPart1Row0574Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0574 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0574 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0574Mark01]; decide +kernel

theorem checkedPart1Row0574Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0574 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0574 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0574Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0574 : indexedFinalGate seedPart1Row0574 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0574) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0574Mark00, checkedPart1Row0574Mark01, checkedPart1Row0574Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0574

theorem checkedPart1Row0575Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0575 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0575 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0575Mark00]; decide +kernel

theorem checkedPart1Row0575Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0575 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0575 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0575Mark01]; decide +kernel

theorem checkedPart1Row0575Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0575 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0575 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0575Mark02]; decide +kernel

theorem checkedPart1Row0575Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0575 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0575 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0575Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0575 : indexedFinalGate seedPart1Row0575 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0575) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0575Mark00, checkedPart1Row0575Mark01, checkedPart1Row0575Mark02, checkedPart1Row0575Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0575

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
