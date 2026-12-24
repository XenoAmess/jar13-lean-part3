module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0800To0808
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0800Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0800 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0800 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0800Mark00]; decide +kernel

theorem checkedPart2Row0800Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0800 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0800 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0800Mark01]; decide +kernel

theorem checkedPart2Row0800Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0800 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0800 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0800Mark02]; decide +kernel

theorem checkedPart2Row0800Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0800 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0800 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0800Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0800 : indexedFinalGate seedPart2Row0800 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0800) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0800Mark00, checkedPart2Row0800Mark01, checkedPart2Row0800Mark02, checkedPart2Row0800Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0800

theorem checkedPart2Row0801Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0801 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0801 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0801Mark00]; decide +kernel

theorem checkedPart2Row0801Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0801 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0801 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0801Mark01]; decide +kernel

theorem checkedPart2Row0801Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0801 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0801 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0801Mark02]; decide +kernel

theorem checkedPart2Row0801Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0801 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0801 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0801Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0801 : indexedFinalGate seedPart2Row0801 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0801) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0801Mark00, checkedPart2Row0801Mark01, checkedPart2Row0801Mark02, checkedPart2Row0801Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0801

theorem checkedPart2Row0802Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0802 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0802 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0802Mark00]; decide +kernel

theorem checkedPart2Row0802Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0802 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0802 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0802Mark01]; decide +kernel

theorem checkedPart2Row0802Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0802 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0802 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0802Mark02]; decide +kernel

theorem checkedPart2Row0802Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0802 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0802 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0802Mark03]; decide +kernel

theorem checkedPart2Row0802Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0802 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0802 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0802Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0802 : indexedFinalGate seedPart2Row0802 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0802) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0802Mark00, checkedPart2Row0802Mark01, checkedPart2Row0802Mark02, checkedPart2Row0802Mark03, checkedPart2Row0802Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0802

theorem checkedPart2Row0803Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0803 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0803 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0803Mark00]; decide +kernel

theorem checkedPart2Row0803Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0803 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0803 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0803Mark01]; decide +kernel

theorem checkedPart2Row0803Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0803 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0803 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0803Mark02]; decide +kernel

theorem checkedPart2Row0803Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0803 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0803 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0803Mark03]; decide +kernel

theorem checkedPart2Row0803Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0803 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0803 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0803Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0803 : indexedFinalGate seedPart2Row0803 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0803) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0803Mark00, checkedPart2Row0803Mark01, checkedPart2Row0803Mark02, checkedPart2Row0803Mark03, checkedPart2Row0803Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0803

theorem checkedPart2Row0804Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0804 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0804 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0804Mark00]; decide +kernel

theorem checkedPart2Row0804Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0804 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0804 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0804Mark01]; decide +kernel

theorem checkedPart2Row0804Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0804 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0804 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0804Mark02]; decide +kernel

theorem checkedPart2Row0804Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0804 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0804 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0804Mark03]; decide +kernel

theorem checkedPart2Row0804Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0804 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0804 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0804Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0804 : indexedFinalGate seedPart2Row0804 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0804) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0804Mark00, checkedPart2Row0804Mark01, checkedPart2Row0804Mark02, checkedPart2Row0804Mark03, checkedPart2Row0804Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0804

theorem checkedPart2Row0805Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0805 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0805 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0805Mark00]; decide +kernel

theorem checkedPart2Row0805Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0805 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0805 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0805Mark01]; decide +kernel

theorem checkedPart2Row0805Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0805 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0805 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0805Mark02]; decide +kernel

theorem checkedPart2Row0805Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0805 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0805 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0805Mark03]; decide +kernel

theorem checkedPart2Row0805Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0805 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0805 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0805Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0805 : indexedFinalGate seedPart2Row0805 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0805) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0805Mark00, checkedPart2Row0805Mark01, checkedPart2Row0805Mark02, checkedPart2Row0805Mark03, checkedPart2Row0805Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0805

theorem checkedPart2Row0806Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0806 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0806 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0806Mark01]; decide +kernel

theorem checkedPart2Row0806Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0806 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0806 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0806Mark02]; decide +kernel

theorem checkedPart2Row0806Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0806 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0806 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0806Mark03]; decide +kernel

theorem checkedPart2Row0806Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0806 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0806 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0806Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0806 : indexedFinalGate seedPart2Row0806 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0806) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0806Mark01, checkedPart2Row0806Mark02, checkedPart2Row0806Mark03, checkedPart2Row0806Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0806

theorem checkedPart2Row0807Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0807 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0807 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0807Mark00]; decide +kernel

theorem checkedPart2Row0807Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0807 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0807 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0807Mark01]; decide +kernel

theorem checkedPart2Row0807Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0807 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0807 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0807Mark02]; decide +kernel

theorem checkedPart2Row0807Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0807 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0807 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0807Mark03]; decide +kernel

theorem checkedPart2Row0807Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0807 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0807 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0807Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0807 : indexedFinalGate seedPart2Row0807 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0807) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0807Mark00, checkedPart2Row0807Mark01, checkedPart2Row0807Mark02, checkedPart2Row0807Mark03, checkedPart2Row0807Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0807

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
