module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0520To0528
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0520Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0520 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0520 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0520Mark00]; decide +kernel

theorem checkedPart1Row0520Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0520 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0520 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0520Mark01]; decide +kernel

theorem checkedPart1Row0520Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0520 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0520 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0520Mark02]; decide +kernel

theorem checkedPart1Row0520Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0520 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0520 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0520Mark03]; decide +kernel

theorem checkedPart1Row0520Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0520 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0520 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0520Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0520 : indexedFinalGate seedPart1Row0520 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0520) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0520Mark00, checkedPart1Row0520Mark01, checkedPart1Row0520Mark02, checkedPart1Row0520Mark03, checkedPart1Row0520Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0520

theorem checkedPart1Row0521Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0521 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0521 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0521Mark00]; decide +kernel

theorem checkedPart1Row0521Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0521 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0521 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0521Mark01]; decide +kernel

theorem checkedPart1Row0521Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0521 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0521 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0521Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0521 : indexedFinalGate seedPart1Row0521 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0521) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0521Mark00, checkedPart1Row0521Mark01, checkedPart1Row0521Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0521

theorem checkedPart1Row0522Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0522 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0522 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0522Mark00]; decide +kernel

theorem checkedPart1Row0522Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0522 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0522 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0522Mark01]; decide +kernel

theorem checkedPart1Row0522Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0522 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0522 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0522Mark02]; decide +kernel

theorem checkedPart1Row0522Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0522 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0522 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0522Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0522 : indexedFinalGate seedPart1Row0522 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0522) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0522Mark00, checkedPart1Row0522Mark01, checkedPart1Row0522Mark02, checkedPart1Row0522Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0522

theorem checkedPart1Row0523Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0523 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0523 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0523Mark00]; decide +kernel

theorem checkedPart1Row0523Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0523 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0523 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0523Mark01]; decide +kernel

theorem checkedPart1Row0523Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0523 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0523 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0523Mark02]; decide +kernel

theorem checkedPart1Row0523Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0523 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0523 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0523Mark03]; decide +kernel

theorem checkedPart1Row0523Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0523 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0523 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0523Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0523 : indexedFinalGate seedPart1Row0523 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0523) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0523Mark00, checkedPart1Row0523Mark01, checkedPart1Row0523Mark02, checkedPart1Row0523Mark03, checkedPart1Row0523Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0523

theorem checkedPart1Row0524Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0524 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0524 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0524Mark00]; decide +kernel

theorem checkedPart1Row0524Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0524 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0524 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0524Mark01]; decide +kernel

theorem checkedPart1Row0524Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0524 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0524 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0524Mark02]; decide +kernel

theorem checkedPart1Row0524Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0524 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0524 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0524Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0524 : indexedFinalGate seedPart1Row0524 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0524) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0524Mark00, checkedPart1Row0524Mark01, checkedPart1Row0524Mark02, checkedPart1Row0524Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0524

theorem checkedPart1Row0525Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0525 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0525 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0525Mark00]; decide +kernel

theorem checkedPart1Row0525Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0525 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0525 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0525Mark01]; decide +kernel

theorem checkedPart1Row0525Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0525 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0525 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0525Mark02]; decide +kernel

theorem checkedPart1Row0525Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0525 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0525 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0525Mark03]; decide +kernel

theorem checkedPart1Row0525Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0525 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0525 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0525Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0525 : indexedFinalGate seedPart1Row0525 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0525) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0525Mark00, checkedPart1Row0525Mark01, checkedPart1Row0525Mark02, checkedPart1Row0525Mark03, checkedPart1Row0525Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0525

theorem checkedPart1Row0526Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0526 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0526 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0526Mark00]; decide +kernel

theorem checkedPart1Row0526Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0526 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0526 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0526Mark01]; decide +kernel

theorem checkedPart1Row0526Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0526 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0526 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0526Mark02]; decide +kernel

theorem checkedPart1Row0526Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0526 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0526 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0526Mark03]; decide +kernel

theorem checkedPart1Row0526Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0526 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0526 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0526Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0526 : indexedFinalGate seedPart1Row0526 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0526) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0526Mark00, checkedPart1Row0526Mark01, checkedPart1Row0526Mark02, checkedPart1Row0526Mark03, checkedPart1Row0526Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0526

theorem checkedPart1Row0527Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0527 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0527 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0527Mark01]; decide +kernel

theorem checkedPart1Row0527Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0527 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0527 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0527Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0527 : indexedFinalGate seedPart1Row0527 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0527) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0527Mark01, checkedPart1Row0527Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0527

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
