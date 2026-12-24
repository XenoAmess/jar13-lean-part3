module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0840To0848
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0840Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0840 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0840 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0840Mark00]; decide +kernel

theorem checkedPart2Row0840Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0840 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0840 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0840Mark01]; decide +kernel

theorem checkedPart2Row0840Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0840 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0840 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0840Mark02]; decide +kernel

theorem checkedPart2Row0840Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0840 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0840 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0840Mark03]; decide +kernel

theorem checkedPart2Row0840Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0840 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0840 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0840Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0840 : indexedFinalGate seedPart2Row0840 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0840) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0840Mark00, checkedPart2Row0840Mark01, checkedPart2Row0840Mark02, checkedPart2Row0840Mark03, checkedPart2Row0840Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0840

theorem checkedPart2Row0841Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0841 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0841 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0841Mark00]; decide +kernel

theorem checkedPart2Row0841Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0841 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0841 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0841Mark01]; decide +kernel

theorem checkedPart2Row0841Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0841 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0841 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0841Mark02]; decide +kernel

theorem checkedPart2Row0841Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0841 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0841 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0841Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0841 : indexedFinalGate seedPart2Row0841 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0841) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0841Mark00, checkedPart2Row0841Mark01, checkedPart2Row0841Mark02, checkedPart2Row0841Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0841

theorem checkedPart2Row0842Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0842 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0842 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0842Mark00]; decide +kernel

theorem checkedPart2Row0842Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0842 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0842 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0842Mark01]; decide +kernel

theorem checkedPart2Row0842Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0842 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0842 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0842Mark02]; decide +kernel

theorem checkedPart2Row0842Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0842 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0842 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0842Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0842 : indexedFinalGate seedPart2Row0842 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0842) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0842Mark00, checkedPart2Row0842Mark01, checkedPart2Row0842Mark02, checkedPart2Row0842Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0842

theorem checkedPart2Row0843Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0843 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0843 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0843Mark00]; decide +kernel

theorem checkedPart2Row0843Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0843 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0843 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0843Mark01]; decide +kernel

theorem checkedPart2Row0843Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0843 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0843 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0843Mark02]; decide +kernel

theorem checkedPart2Row0843Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0843 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0843 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0843Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0843 : indexedFinalGate seedPart2Row0843 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0843) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0843Mark00, checkedPart2Row0843Mark01, checkedPart2Row0843Mark02, checkedPart2Row0843Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0843

theorem checkedPart2Row0844Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0844 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0844 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0844Mark00]; decide +kernel

theorem checkedPart2Row0844Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0844 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0844 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0844Mark01]; decide +kernel

theorem checkedPart2Row0844Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0844 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0844 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0844Mark02]; decide +kernel

theorem checkedPart2Row0844Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0844 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0844 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0844Mark03]; decide +kernel

theorem checkedPart2Row0844Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0844 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0844 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0844Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0844 : indexedFinalGate seedPart2Row0844 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0844) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0844Mark00, checkedPart2Row0844Mark01, checkedPart2Row0844Mark02, checkedPart2Row0844Mark03, checkedPart2Row0844Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0844

theorem checkedPart2Row0845Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0845 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0845 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0845Mark00]; decide +kernel

theorem checkedPart2Row0845Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0845 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0845 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0845Mark01]; decide +kernel

theorem checkedPart2Row0845Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0845 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0845 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0845Mark02]; decide +kernel

theorem checkedPart2Row0845Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0845 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0845 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0845Mark03]; decide +kernel

theorem checkedPart2Row0845Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0845 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0845 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0845Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0845 : indexedFinalGate seedPart2Row0845 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0845) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0845Mark00, checkedPart2Row0845Mark01, checkedPart2Row0845Mark02, checkedPart2Row0845Mark03, checkedPart2Row0845Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0845

theorem checkedPart2Row0846Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0846 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0846 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0846Mark00]; decide +kernel

theorem checkedPart2Row0846Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0846 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0846 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0846Mark01]; decide +kernel

theorem checkedPart2Row0846Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0846 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0846 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0846Mark02]; decide +kernel

theorem checkedPart2Row0846Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0846 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0846 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0846Mark03]; decide +kernel

theorem checkedPart2Row0846Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0846 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0846 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0846Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0846 : indexedFinalGate seedPart2Row0846 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0846) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0846Mark00, checkedPart2Row0846Mark01, checkedPart2Row0846Mark02, checkedPart2Row0846Mark03, checkedPart2Row0846Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0846

theorem checkedPart2Row0847Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0847 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0847 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0847Mark00]; decide +kernel

theorem checkedPart2Row0847Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0847 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0847 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0847Mark01]; decide +kernel

theorem checkedPart2Row0847Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0847 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0847 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0847Mark02]; decide +kernel

theorem checkedPart2Row0847Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0847 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0847 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0847Mark03]; decide +kernel

theorem checkedPart2Row0847Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0847 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0847 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0847Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0847 : indexedFinalGate seedPart2Row0847 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0847) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0847Mark00, checkedPart2Row0847Mark01, checkedPart2Row0847Mark02, checkedPart2Row0847Mark03, checkedPart2Row0847Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0847

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
