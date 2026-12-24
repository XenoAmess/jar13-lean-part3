module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0736To0744
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0736Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0736 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0736 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0736Mark00]; decide +kernel

theorem checkedPart2Row0736Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0736 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0736 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0736Mark01]; decide +kernel

theorem checkedPart2Row0736Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0736 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0736 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0736Mark02]; decide +kernel

theorem checkedPart2Row0736Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0736 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0736 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0736Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0736 : indexedFinalGate seedPart2Row0736 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0736) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0736Mark00, checkedPart2Row0736Mark01, checkedPart2Row0736Mark02, checkedPart2Row0736Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0736

theorem checkedPart2Row0737Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0737 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0737 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0737Mark00]; decide +kernel

theorem checkedPart2Row0737Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0737 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0737 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0737Mark01]; decide +kernel

theorem checkedPart2Row0737Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0737 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0737 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0737Mark02]; decide +kernel

theorem checkedPart2Row0737Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0737 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0737 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0737Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0737 : indexedFinalGate seedPart2Row0737 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0737) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0737Mark00, checkedPart2Row0737Mark01, checkedPart2Row0737Mark02, checkedPart2Row0737Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0737

theorem checkedPart2Row0738Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0738 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0738 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0738Mark00]; decide +kernel

theorem checkedPart2Row0738Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0738 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0738 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0738Mark01]; decide +kernel

theorem checkedPart2Row0738Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0738 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0738 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0738Mark02]; decide +kernel

theorem checkedPart2Row0738Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0738 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0738 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0738Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0738 : indexedFinalGate seedPart2Row0738 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0738) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0738Mark00, checkedPart2Row0738Mark01, checkedPart2Row0738Mark02, checkedPart2Row0738Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0738

theorem checkedPart2Row0739Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0739 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0739 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0739Mark00]; decide +kernel

theorem checkedPart2Row0739Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0739 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0739 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0739Mark01]; decide +kernel

theorem checkedPart2Row0739Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0739 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0739 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0739Mark02]; decide +kernel

theorem checkedPart2Row0739Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0739 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0739 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0739Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0739 : indexedFinalGate seedPart2Row0739 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0739) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0739Mark00, checkedPart2Row0739Mark01, checkedPart2Row0739Mark02, checkedPart2Row0739Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0739

theorem checkedPart2Row0740Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0740 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0740 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0740Mark00]; decide +kernel

theorem checkedPart2Row0740Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0740 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0740 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0740Mark01]; decide +kernel

theorem checkedPart2Row0740Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0740 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0740 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0740Mark02]; decide +kernel

theorem checkedPart2Row0740Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0740 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0740 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0740Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0740 : indexedFinalGate seedPart2Row0740 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0740) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0740Mark00, checkedPart2Row0740Mark01, checkedPart2Row0740Mark02, checkedPart2Row0740Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0740

theorem checkedPart2Row0741Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0741 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0741 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0741Mark01]; decide +kernel

theorem checkedPart2Row0741Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0741 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0741 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0741Mark02]; decide +kernel

theorem checkedPart2Row0741Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0741 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0741 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0741Mark03]; decide +kernel

theorem checkedPart2Row0741Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0741 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0741 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0741Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0741 : indexedFinalGate seedPart2Row0741 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0741) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0741Mark01, checkedPart2Row0741Mark02, checkedPart2Row0741Mark03, checkedPart2Row0741Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0741

theorem checkedPart2Row0742Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0742 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0742 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0742Mark00]; decide +kernel

theorem checkedPart2Row0742Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0742 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0742 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0742Mark01]; decide +kernel

theorem checkedPart2Row0742Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0742 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0742 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0742Mark02]; decide +kernel

theorem checkedPart2Row0742Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0742 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0742 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0742Mark03]; decide +kernel

theorem checkedPart2Row0742Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0742 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0742 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0742Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0742 : indexedFinalGate seedPart2Row0742 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0742) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0742Mark00, checkedPart2Row0742Mark01, checkedPart2Row0742Mark02, checkedPart2Row0742Mark03, checkedPart2Row0742Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0742

theorem checkedPart2Row0743Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0743 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0743 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0743Mark00]; decide +kernel

theorem checkedPart2Row0743Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0743 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0743 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0743Mark01]; decide +kernel

theorem checkedPart2Row0743Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0743 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0743 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0743Mark02]; decide +kernel

theorem checkedPart2Row0743Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0743 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0743 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0743Mark03]; decide +kernel

theorem checkedPart2Row0743Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0743 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0743 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0743Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0743 : indexedFinalGate seedPart2Row0743 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0743) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0743Mark00, checkedPart2Row0743Mark01, checkedPart2Row0743Mark02, checkedPart2Row0743Mark03, checkedPart2Row0743Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0743

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
