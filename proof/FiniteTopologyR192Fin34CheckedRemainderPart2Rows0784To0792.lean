module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0784To0792
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0784Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0784 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0784 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0784Mark00]; decide +kernel

theorem checkedPart2Row0784Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0784 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0784 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0784Mark01]; decide +kernel

theorem checkedPart2Row0784Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0784 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0784 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0784Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0784 : indexedFinalGate seedPart2Row0784 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0784) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0784Mark00, checkedPart2Row0784Mark01, checkedPart2Row0784Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0784

theorem checkedPart2Row0785Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0785 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0785 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0785Mark00]; decide +kernel

theorem checkedPart2Row0785Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0785 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0785 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0785Mark01]; decide +kernel

theorem checkedPart2Row0785Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0785 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0785 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0785Mark02]; decide +kernel

theorem checkedPart2Row0785Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0785 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0785 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0785Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0785 : indexedFinalGate seedPart2Row0785 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0785) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0785Mark00, checkedPart2Row0785Mark01, checkedPart2Row0785Mark02, checkedPart2Row0785Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0785

theorem checkedPart2Row0786Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0786 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0786 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0786Mark00]; decide +kernel

theorem checkedPart2Row0786Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0786 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0786 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0786Mark01]; decide +kernel

theorem checkedPart2Row0786Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0786 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0786 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0786Mark02]; decide +kernel

theorem checkedPart2Row0786Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0786 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0786 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0786Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0786 : indexedFinalGate seedPart2Row0786 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0786) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0786Mark00, checkedPart2Row0786Mark01, checkedPart2Row0786Mark02, checkedPart2Row0786Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0786

theorem checkedPart2Row0787Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0787 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0787 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0787Mark00]; decide +kernel

theorem checkedPart2Row0787Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0787 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0787 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0787Mark01]; decide +kernel

theorem checkedPart2Row0787Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0787 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0787 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0787Mark02]; decide +kernel

theorem checkedPart2Row0787Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0787 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0787 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0787Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0787 : indexedFinalGate seedPart2Row0787 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0787) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0787Mark00, checkedPart2Row0787Mark01, checkedPart2Row0787Mark02, checkedPart2Row0787Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0787

theorem checkedPart2Row0788Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0788 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0788 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0788Mark00]; decide +kernel

theorem checkedPart2Row0788Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0788 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0788 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0788Mark01]; decide +kernel

theorem checkedPart2Row0788Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0788 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0788 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0788Mark02]; decide +kernel

theorem checkedPart2Row0788Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0788 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0788 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0788Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0788 : indexedFinalGate seedPart2Row0788 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0788) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0788Mark00, checkedPart2Row0788Mark01, checkedPart2Row0788Mark02, checkedPart2Row0788Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0788

theorem checkedPart2Row0789Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0789 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0789 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0789Mark00]; decide +kernel

theorem checkedPart2Row0789Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0789 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0789 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0789Mark01]; decide +kernel

theorem checkedPart2Row0789Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0789 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0789 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0789Mark02]; decide +kernel

theorem checkedPart2Row0789Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0789 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0789 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0789Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0789 : indexedFinalGate seedPart2Row0789 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0789) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0789Mark00, checkedPart2Row0789Mark01, checkedPart2Row0789Mark02, checkedPart2Row0789Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0789

theorem checkedPart2Row0790Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0790 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0790 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0790Mark00]; decide +kernel

theorem checkedPart2Row0790Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0790 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0790 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0790Mark01]; decide +kernel

theorem checkedPart2Row0790Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0790 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0790 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0790Mark02]; decide +kernel

theorem checkedPart2Row0790Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0790 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0790 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0790Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0790 : indexedFinalGate seedPart2Row0790 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0790) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0790Mark00, checkedPart2Row0790Mark01, checkedPart2Row0790Mark02, checkedPart2Row0790Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0790

theorem checkedPart2Row0791Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0791 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0791 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0791Mark00]; decide +kernel

theorem checkedPart2Row0791Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0791 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0791 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0791Mark01]; decide +kernel

theorem checkedPart2Row0791Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0791 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0791 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0791Mark02]; decide +kernel

theorem checkedPart2Row0791Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0791 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0791 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0791Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0791 : indexedFinalGate seedPart2Row0791 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0791) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0791Mark00, checkedPart2Row0791Mark01, checkedPart2Row0791Mark02, checkedPart2Row0791Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0791

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
