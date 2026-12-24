module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0640To0648
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0640Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0640 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0640 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0640Mark00]; decide +kernel

theorem checkedPart2Row0640Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0640 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0640 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0640Mark01]; decide +kernel

theorem checkedPart2Row0640Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0640 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0640 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0640Mark02]; decide +kernel

theorem checkedPart2Row0640Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0640 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0640 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0640Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0640 : indexedFinalGate seedPart2Row0640 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0640) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0640Mark00, checkedPart2Row0640Mark01, checkedPart2Row0640Mark02, checkedPart2Row0640Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0640

theorem checkedPart2Row0641Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0641 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0641 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0641Mark00]; decide +kernel

theorem checkedPart2Row0641Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0641 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0641 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0641Mark01]; decide +kernel

theorem checkedPart2Row0641Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0641 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0641 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0641Mark02]; decide +kernel

theorem checkedPart2Row0641Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0641 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0641 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0641Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0641 : indexedFinalGate seedPart2Row0641 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0641) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0641Mark00, checkedPart2Row0641Mark01, checkedPart2Row0641Mark02, checkedPart2Row0641Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0641

theorem checkedPart2Row0642Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0642 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0642 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0642Mark00]; decide +kernel

theorem checkedPart2Row0642Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0642 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0642 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0642Mark01]; decide +kernel

theorem checkedPart2Row0642Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0642 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0642 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0642Mark02]; decide +kernel

theorem checkedPart2Row0642Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0642 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0642 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0642Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0642 : indexedFinalGate seedPart2Row0642 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0642) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0642Mark00, checkedPart2Row0642Mark01, checkedPart2Row0642Mark02, checkedPart2Row0642Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0642

theorem checkedPart2Row0643Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0643 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0643 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0643Mark00]; decide +kernel

theorem checkedPart2Row0643Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0643 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0643 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0643Mark01]; decide +kernel

theorem checkedPart2Row0643Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0643 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0643 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0643Mark02]; decide +kernel

theorem checkedPart2Row0643Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0643 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0643 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0643Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0643 : indexedFinalGate seedPart2Row0643 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0643) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0643Mark00, checkedPart2Row0643Mark01, checkedPart2Row0643Mark02, checkedPart2Row0643Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0643

theorem checkedPart2Row0644Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0644 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0644 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0644Mark00]; decide +kernel

theorem checkedPart2Row0644Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0644 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0644 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0644Mark01]; decide +kernel

theorem checkedPart2Row0644Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0644 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0644 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0644Mark02]; decide +kernel

theorem checkedPart2Row0644Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0644 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0644 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0644Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0644 : indexedFinalGate seedPart2Row0644 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0644) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0644Mark00, checkedPart2Row0644Mark01, checkedPart2Row0644Mark02, checkedPart2Row0644Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0644

theorem checkedPart2Row0645Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0645 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0645 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0645Mark00]; decide +kernel

theorem checkedPart2Row0645Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0645 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0645 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0645Mark01]; decide +kernel

theorem checkedPart2Row0645Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0645 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0645 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0645Mark02]; decide +kernel

theorem checkedPart2Row0645Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0645 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0645 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0645Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0645 : indexedFinalGate seedPart2Row0645 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0645) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0645Mark00, checkedPart2Row0645Mark01, checkedPart2Row0645Mark02, checkedPart2Row0645Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0645

theorem checkedPart2Row0646Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0646 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0646 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0646Mark00]; decide +kernel

theorem checkedPart2Row0646Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0646 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0646 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0646Mark01]; decide +kernel

theorem checkedPart2Row0646Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0646 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0646 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0646Mark02]; decide +kernel

theorem checkedPart2Row0646Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0646 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0646 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0646Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0646 : indexedFinalGate seedPart2Row0646 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0646) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0646Mark00, checkedPart2Row0646Mark01, checkedPart2Row0646Mark02, checkedPart2Row0646Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0646

theorem checkedPart2Row0647Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0647 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0647 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0647Mark00]; decide +kernel

theorem checkedPart2Row0647Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0647 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0647 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0647Mark01]; decide +kernel

theorem checkedPart2Row0647Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0647 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0647 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0647Mark02]; decide +kernel

theorem checkedPart2Row0647Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0647 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0647 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0647Mark03]; decide +kernel

theorem checkedPart2Row0647Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0647 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0647 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0647Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0647 : indexedFinalGate seedPart2Row0647 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0647) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0647Mark00, checkedPart2Row0647Mark01, checkedPart2Row0647Mark02, checkedPart2Row0647Mark03, checkedPart2Row0647Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0647

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
