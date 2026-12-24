module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0792To0800
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0792Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0792 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0792 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0792Mark00]; decide +kernel

theorem checkedPart2Row0792Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0792 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0792 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0792Mark01]; decide +kernel

theorem checkedPart2Row0792Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0792 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0792 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0792Mark02]; decide +kernel

theorem checkedPart2Row0792Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0792 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0792 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0792Mark03]; decide +kernel

theorem checkedPart2Row0792Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0792 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0792 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0792Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0792 : indexedFinalGate seedPart2Row0792 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0792) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0792Mark00, checkedPart2Row0792Mark01, checkedPart2Row0792Mark02, checkedPart2Row0792Mark03, checkedPart2Row0792Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0792

theorem checkedPart2Row0793Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0793 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0793 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0793Mark00]; decide +kernel

theorem checkedPart2Row0793Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0793 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0793 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0793Mark01]; decide +kernel

theorem checkedPart2Row0793Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0793 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0793 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0793Mark02]; decide +kernel

theorem checkedPart2Row0793Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0793 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0793 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0793Mark03]; decide +kernel

theorem checkedPart2Row0793Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0793 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0793 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0793Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0793 : indexedFinalGate seedPart2Row0793 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0793) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0793Mark00, checkedPart2Row0793Mark01, checkedPart2Row0793Mark02, checkedPart2Row0793Mark03, checkedPart2Row0793Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0793

theorem checkedPart2Row0794Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0794 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0794 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0794Mark00]; decide +kernel

theorem checkedPart2Row0794Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0794 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0794 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0794Mark01]; decide +kernel

theorem checkedPart2Row0794Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0794 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0794 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0794Mark02]; decide +kernel

theorem checkedPart2Row0794Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0794 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0794 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0794Mark03]; decide +kernel

theorem checkedPart2Row0794Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0794 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0794 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0794Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0794 : indexedFinalGate seedPart2Row0794 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0794) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0794Mark00, checkedPart2Row0794Mark01, checkedPart2Row0794Mark02, checkedPart2Row0794Mark03, checkedPart2Row0794Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0794

theorem checkedPart2Row0795Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0795 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0795 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0795Mark00]; decide +kernel

theorem checkedPart2Row0795Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0795 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0795 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0795Mark01]; decide +kernel

theorem checkedPart2Row0795Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0795 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0795 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0795Mark02]; decide +kernel

theorem checkedPart2Row0795Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0795 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0795 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0795Mark03]; decide +kernel

theorem checkedPart2Row0795Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0795 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0795 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0795Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0795 : indexedFinalGate seedPart2Row0795 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0795) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0795Mark00, checkedPart2Row0795Mark01, checkedPart2Row0795Mark02, checkedPart2Row0795Mark03, checkedPart2Row0795Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0795

theorem checkedPart2Row0796Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0796 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0796 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0796Mark00]; decide +kernel

theorem checkedPart2Row0796Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0796 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0796 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0796Mark01]; decide +kernel

theorem checkedPart2Row0796Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0796 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0796 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0796Mark02]; decide +kernel

theorem checkedPart2Row0796Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0796 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0796 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0796Mark03]; decide +kernel

theorem checkedPart2Row0796Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0796 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0796 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0796Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0796 : indexedFinalGate seedPart2Row0796 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0796) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0796Mark00, checkedPart2Row0796Mark01, checkedPart2Row0796Mark02, checkedPart2Row0796Mark03, checkedPart2Row0796Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0796

theorem checkedPart2Row0797Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0797 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0797 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0797Mark00]; decide +kernel

theorem checkedPart2Row0797Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0797 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0797 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0797Mark01]; decide +kernel

theorem checkedPart2Row0797Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0797 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0797 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0797Mark02]; decide +kernel

theorem checkedPart2Row0797Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0797 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0797 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0797Mark03]; decide +kernel

theorem checkedPart2Row0797Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0797 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0797 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0797Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0797 : indexedFinalGate seedPart2Row0797 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0797) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0797Mark00, checkedPart2Row0797Mark01, checkedPart2Row0797Mark02, checkedPart2Row0797Mark03, checkedPart2Row0797Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0797

theorem checkedPart2Row0798Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0798 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0798 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0798Mark00]; decide +kernel

theorem checkedPart2Row0798Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0798 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0798 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0798Mark01]; decide +kernel

theorem checkedPart2Row0798Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0798 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0798 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0798Mark02]; decide +kernel

theorem checkedPart2Row0798Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0798 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0798 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0798Mark03]; decide +kernel

theorem checkedPart2Row0798Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0798 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0798 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0798Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0798 : indexedFinalGate seedPart2Row0798 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0798) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0798Mark00, checkedPart2Row0798Mark01, checkedPart2Row0798Mark02, checkedPart2Row0798Mark03, checkedPart2Row0798Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0798

theorem checkedPart2Row0799Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0799 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0799 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0799Mark00]; decide +kernel

theorem checkedPart2Row0799Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0799 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0799 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0799Mark01]; decide +kernel

theorem checkedPart2Row0799Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0799 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0799 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0799Mark02]; decide +kernel

theorem checkedPart2Row0799Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0799 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0799 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0799Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0799 : indexedFinalGate seedPart2Row0799 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0799) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0799Mark00, checkedPart2Row0799Mark01, checkedPart2Row0799Mark02, checkedPart2Row0799Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0799

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
