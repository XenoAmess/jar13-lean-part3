module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0720To0728
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0720Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0720 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0720 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0720Mark00]; decide +kernel

theorem checkedPart2Row0720Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0720 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0720 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0720Mark01]; decide +kernel

theorem checkedPart2Row0720Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0720 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0720 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0720Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0720 : indexedFinalGate seedPart2Row0720 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0720) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0720Mark00, checkedPart2Row0720Mark01, checkedPart2Row0720Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0720

theorem checkedPart2Row0721Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0721 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0721 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0721Mark01]; decide +kernel

theorem checkedPart2Row0721Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0721 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0721 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0721Mark02]; decide +kernel

theorem checkedPart2Row0721Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0721 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0721 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0721Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0721 : indexedFinalGate seedPart2Row0721 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0721) =
      ([1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0721Mark01, checkedPart2Row0721Mark02, checkedPart2Row0721Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0721

theorem checkedPart2Row0722Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0722 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0722 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0722Mark00]; decide +kernel

theorem checkedPart2Row0722Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0722 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0722 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0722Mark01]; decide +kernel

theorem checkedPart2Row0722Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0722 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0722 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0722Mark02]; decide +kernel

theorem checkedPart2Row0722Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0722 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0722 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0722Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0722 : indexedFinalGate seedPart2Row0722 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0722) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0722Mark00, checkedPart2Row0722Mark01, checkedPart2Row0722Mark02, checkedPart2Row0722Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0722

theorem checkedPart2Row0723Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0723 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0723 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0723Mark00]; decide +kernel

theorem checkedPart2Row0723Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0723 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0723 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0723Mark01]; decide +kernel

theorem checkedPart2Row0723Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0723 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0723 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0723Mark02]; decide +kernel

theorem checkedPart2Row0723Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0723 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0723 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0723Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0723 : indexedFinalGate seedPart2Row0723 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0723) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0723Mark00, checkedPart2Row0723Mark01, checkedPart2Row0723Mark02, checkedPart2Row0723Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0723

theorem checkedPart2Row0724Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0724 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0724 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0724Mark01]; decide +kernel

theorem checkedPart2Row0724Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0724 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0724 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0724Mark02]; decide +kernel

theorem checkedPart2Row0724Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0724 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0724 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0724Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0724 : indexedFinalGate seedPart2Row0724 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0724) =
      ([1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0724Mark01, checkedPart2Row0724Mark02, checkedPart2Row0724Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0724

theorem checkedPart2Row0725Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0725 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0725 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0725Mark00]; decide +kernel

theorem checkedPart2Row0725Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0725 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0725 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0725Mark01]; decide +kernel

theorem checkedPart2Row0725Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0725 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0725 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0725Mark02]; decide +kernel

theorem checkedPart2Row0725Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0725 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0725 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0725Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0725 : indexedFinalGate seedPart2Row0725 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0725) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0725Mark00, checkedPart2Row0725Mark01, checkedPart2Row0725Mark02, checkedPart2Row0725Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0725

theorem checkedPart2Row0726Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0726 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0726 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0726Mark00]; decide +kernel

theorem checkedPart2Row0726Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0726 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0726 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0726Mark01]; decide +kernel

theorem checkedPart2Row0726Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0726 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0726 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0726Mark02]; decide +kernel

theorem checkedPart2Row0726Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0726 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0726 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0726Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0726 : indexedFinalGate seedPart2Row0726 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0726) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0726Mark00, checkedPart2Row0726Mark01, checkedPart2Row0726Mark02, checkedPart2Row0726Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0726

theorem checkedPart2Row0727Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0727 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0727 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0727Mark01]; decide +kernel

theorem checkedPart2Row0727Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0727 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0727 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0727Mark02]; decide +kernel

theorem checkedPart2Row0727Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0727 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0727 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0727Mark03]; decide +kernel

theorem checkedPart2Row0727Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0727 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0727 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0727Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0727 : indexedFinalGate seedPart2Row0727 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0727) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0727Mark01, checkedPart2Row0727Mark02, checkedPart2Row0727Mark03, checkedPart2Row0727Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0727

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
