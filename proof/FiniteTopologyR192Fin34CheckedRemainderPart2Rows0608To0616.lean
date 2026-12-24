module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0608To0616
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0608Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0608 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0608 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0608Mark00]; decide +kernel

theorem checkedPart2Row0608Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0608 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0608 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0608Mark01]; decide +kernel

theorem checkedPart2Row0608Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0608 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0608 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0608Mark02]; decide +kernel

theorem checkedPart2Row0608Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0608 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0608 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0608Mark03]; decide +kernel

theorem checkedPart2Row0608Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0608 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0608 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0608Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0608 : indexedFinalGate seedPart2Row0608 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0608) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0608Mark00, checkedPart2Row0608Mark01, checkedPart2Row0608Mark02, checkedPart2Row0608Mark03, checkedPart2Row0608Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0608

theorem checkedPart2Row0609Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0609 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0609 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0609Mark00]; decide +kernel

theorem checkedPart2Row0609Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0609 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0609 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0609Mark01]; decide +kernel

theorem checkedPart2Row0609Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0609 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0609 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0609Mark02]; decide +kernel

theorem checkedPart2Row0609Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0609 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0609 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0609Mark03]; decide +kernel

theorem checkedPart2Row0609Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0609 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0609 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0609Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0609 : indexedFinalGate seedPart2Row0609 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0609) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0609Mark00, checkedPart2Row0609Mark01, checkedPart2Row0609Mark02, checkedPart2Row0609Mark03, checkedPart2Row0609Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0609

theorem checkedPart2Row0610Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0610 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0610 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0610Mark00]; decide +kernel

theorem checkedPart2Row0610Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0610 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0610 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0610Mark01]; decide +kernel

theorem checkedPart2Row0610Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0610 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0610 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0610Mark02]; decide +kernel

theorem checkedPart2Row0610Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0610 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0610 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0610Mark03]; decide +kernel

theorem checkedPart2Row0610Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0610 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0610 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0610Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0610 : indexedFinalGate seedPart2Row0610 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0610) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0610Mark00, checkedPart2Row0610Mark01, checkedPart2Row0610Mark02, checkedPart2Row0610Mark03, checkedPart2Row0610Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0610

theorem checkedPart2Row0611Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0611 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0611 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0611Mark00]; decide +kernel

theorem checkedPart2Row0611Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0611 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0611 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0611Mark01]; decide +kernel

theorem checkedPart2Row0611Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0611 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0611 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0611Mark02]; decide +kernel

theorem checkedPart2Row0611Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0611 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0611 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0611Mark03]; decide +kernel

theorem checkedPart2Row0611Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0611 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0611 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0611Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0611 : indexedFinalGate seedPart2Row0611 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0611) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0611Mark00, checkedPart2Row0611Mark01, checkedPart2Row0611Mark02, checkedPart2Row0611Mark03, checkedPart2Row0611Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0611

theorem checkedPart2Row0612Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0612 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0612 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0612Mark00]; decide +kernel

theorem checkedPart2Row0612Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0612 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0612 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0612Mark01]; decide +kernel

theorem checkedPart2Row0612Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0612 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0612 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0612Mark02]; decide +kernel

theorem checkedPart2Row0612Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0612 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0612 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0612Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0612 : indexedFinalGate seedPart2Row0612 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0612) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0612Mark00, checkedPart2Row0612Mark01, checkedPart2Row0612Mark02, checkedPart2Row0612Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0612

theorem checkedPart2Row0613Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0613 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0613 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0613Mark00]; decide +kernel

theorem checkedPart2Row0613Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0613 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0613 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0613Mark01]; decide +kernel

theorem checkedPart2Row0613Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0613 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0613 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0613Mark02]; decide +kernel

theorem checkedPart2Row0613Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0613 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0613 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0613Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0613 : indexedFinalGate seedPart2Row0613 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0613) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0613Mark00, checkedPart2Row0613Mark01, checkedPart2Row0613Mark02, checkedPart2Row0613Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0613

theorem checkedPart2Row0614Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0614 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0614 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0614Mark00]; decide +kernel

theorem checkedPart2Row0614Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0614 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0614 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0614Mark01]; decide +kernel

theorem checkedPart2Row0614Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0614 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0614 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0614Mark02]; decide +kernel

theorem checkedPart2Row0614Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0614 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0614 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0614Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0614 : indexedFinalGate seedPart2Row0614 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0614) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0614Mark00, checkedPart2Row0614Mark01, checkedPart2Row0614Mark02, checkedPart2Row0614Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0614

theorem checkedPart2Row0615Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0615 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0615 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0615Mark00]; decide +kernel

theorem checkedPart2Row0615Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0615 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0615 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0615Mark01]; decide +kernel

theorem checkedPart2Row0615Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0615 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0615 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0615Mark02]; decide +kernel

theorem checkedPart2Row0615Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0615 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0615 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0615Mark03]; decide +kernel

theorem checkedPart2Row0615Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0615 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0615 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0615Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0615 : indexedFinalGate seedPart2Row0615 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0615) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0615Mark00, checkedPart2Row0615Mark01, checkedPart2Row0615Mark02, checkedPart2Row0615Mark03, checkedPart2Row0615Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0615

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
