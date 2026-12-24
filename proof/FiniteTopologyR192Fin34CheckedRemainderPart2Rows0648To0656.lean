module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0648To0656
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0648Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0648 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0648 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0648Mark00]; decide +kernel

theorem checkedPart2Row0648Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0648 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0648 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0648Mark01]; decide +kernel

theorem checkedPart2Row0648Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0648 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0648 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0648Mark02]; decide +kernel

theorem checkedPart2Row0648Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0648 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0648 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0648Mark03]; decide +kernel

theorem checkedPart2Row0648Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0648 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0648 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0648Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0648 : indexedFinalGate seedPart2Row0648 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0648) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0648Mark00, checkedPart2Row0648Mark01, checkedPart2Row0648Mark02, checkedPart2Row0648Mark03, checkedPart2Row0648Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0648

theorem checkedPart2Row0649Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0649 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0649 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0649Mark00]; decide +kernel

theorem checkedPart2Row0649Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0649 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0649 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0649Mark01]; decide +kernel

theorem checkedPart2Row0649Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0649 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0649 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0649Mark02]; decide +kernel

theorem checkedPart2Row0649Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0649 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0649 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0649Mark03]; decide +kernel

theorem checkedPart2Row0649Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0649 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0649 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0649Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0649 : indexedFinalGate seedPart2Row0649 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0649) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0649Mark00, checkedPart2Row0649Mark01, checkedPart2Row0649Mark02, checkedPart2Row0649Mark03, checkedPart2Row0649Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0649

theorem checkedPart2Row0650Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0650 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0650 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0650Mark00]; decide +kernel

theorem checkedPart2Row0650Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0650 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0650 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0650Mark01]; decide +kernel

theorem checkedPart2Row0650Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0650 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0650 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0650Mark02]; decide +kernel

theorem checkedPart2Row0650Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0650 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0650 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0650Mark03]; decide +kernel

theorem checkedPart2Row0650Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0650 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0650 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0650Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0650 : indexedFinalGate seedPart2Row0650 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0650) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0650Mark00, checkedPart2Row0650Mark01, checkedPart2Row0650Mark02, checkedPart2Row0650Mark03, checkedPart2Row0650Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0650

theorem checkedPart2Row0651Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0651 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0651 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0651Mark00]; decide +kernel

theorem checkedPart2Row0651Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0651 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0651 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0651Mark01]; decide +kernel

theorem checkedPart2Row0651Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0651 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0651 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0651Mark02]; decide +kernel

theorem checkedPart2Row0651Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0651 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0651 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0651Mark03]; decide +kernel

theorem checkedPart2Row0651Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0651 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0651 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0651Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0651 : indexedFinalGate seedPart2Row0651 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0651) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0651Mark00, checkedPart2Row0651Mark01, checkedPart2Row0651Mark02, checkedPart2Row0651Mark03, checkedPart2Row0651Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0651

theorem checkedPart2Row0652Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0652 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0652 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0652Mark00]; decide +kernel

theorem checkedPart2Row0652Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0652 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0652 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0652Mark01]; decide +kernel

theorem checkedPart2Row0652Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0652 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0652 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0652Mark02]; decide +kernel

theorem checkedPart2Row0652Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0652 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0652 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0652Mark03]; decide +kernel

theorem checkedPart2Row0652Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0652 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0652 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0652Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0652 : indexedFinalGate seedPart2Row0652 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0652) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0652Mark00, checkedPart2Row0652Mark01, checkedPart2Row0652Mark02, checkedPart2Row0652Mark03, checkedPart2Row0652Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0652

theorem checkedPart2Row0653Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0653 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0653 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0653Mark00]; decide +kernel

theorem checkedPart2Row0653Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0653 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0653 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0653Mark01]; decide +kernel

theorem checkedPart2Row0653Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0653 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0653 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0653Mark02]; decide +kernel

theorem checkedPart2Row0653Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0653 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0653 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0653Mark03]; decide +kernel

theorem checkedPart2Row0653Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0653 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0653 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0653Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0653 : indexedFinalGate seedPart2Row0653 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0653) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0653Mark00, checkedPart2Row0653Mark01, checkedPart2Row0653Mark02, checkedPart2Row0653Mark03, checkedPart2Row0653Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0653

theorem checkedPart2Row0654Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0654 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0654 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0654Mark00]; decide +kernel

theorem checkedPart2Row0654Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0654 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0654 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0654Mark01]; decide +kernel

theorem checkedPart2Row0654Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0654 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0654 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0654Mark02]; decide +kernel

theorem checkedPart2Row0654Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0654 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0654 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0654Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0654 : indexedFinalGate seedPart2Row0654 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0654) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0654Mark00, checkedPart2Row0654Mark01, checkedPart2Row0654Mark02, checkedPart2Row0654Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0654

theorem checkedPart2Row0655Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0655 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0655 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0655Mark00]; decide +kernel

theorem checkedPart2Row0655Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0655 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0655 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0655Mark01]; decide +kernel

theorem checkedPart2Row0655Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0655 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0655 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0655Mark02]; decide +kernel

theorem checkedPart2Row0655Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0655 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0655 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0655Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0655 : indexedFinalGate seedPart2Row0655 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0655) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0655Mark00, checkedPart2Row0655Mark01, checkedPart2Row0655Mark02, checkedPart2Row0655Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0655

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
