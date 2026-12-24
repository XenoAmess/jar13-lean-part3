module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0152To0160
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0152Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0152 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0152 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0152Mark00]; decide +kernel

theorem checkedPart2Row0152Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0152 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0152 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0152Mark01]; decide +kernel

theorem checkedPart2Row0152Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0152 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0152 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0152Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0152 : indexedFinalGate seedPart2Row0152 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0152) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0152Mark00, checkedPart2Row0152Mark01, checkedPart2Row0152Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0152

theorem checkedPart2Row0153Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0153 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0153 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0153Mark00]; decide +kernel

theorem checkedPart2Row0153Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0153 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0153 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0153Mark01]; decide +kernel

theorem checkedPart2Row0153Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0153 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0153 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0153Mark02]; decide +kernel

theorem checkedPart2Row0153Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0153 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0153 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0153Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0153 : indexedFinalGate seedPart2Row0153 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0153) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0153Mark00, checkedPart2Row0153Mark01, checkedPart2Row0153Mark02, checkedPart2Row0153Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0153

theorem checkedPart2Row0154Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0154 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0154 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0154Mark00]; decide +kernel

theorem checkedPart2Row0154Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0154 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0154 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0154Mark01]; decide +kernel

theorem checkedPart2Row0154Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0154 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0154 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0154Mark02]; decide +kernel

theorem checkedPart2Row0154Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0154 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0154 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0154Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0154 : indexedFinalGate seedPart2Row0154 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0154) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0154Mark00, checkedPart2Row0154Mark01, checkedPart2Row0154Mark02, checkedPart2Row0154Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0154

theorem checkedPart2Row0155Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0155 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0155 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0155Mark00]; decide +kernel

theorem checkedPart2Row0155Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0155 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0155 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0155Mark01]; decide +kernel

theorem checkedPart2Row0155Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0155 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0155 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0155Mark02]; decide +kernel

theorem checkedPart2Row0155Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0155 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0155 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0155Mark03]; decide +kernel

theorem checkedPart2Row0155Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0155 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0155 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0155Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0155 : indexedFinalGate seedPart2Row0155 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0155) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0155Mark00, checkedPart2Row0155Mark01, checkedPart2Row0155Mark02, checkedPart2Row0155Mark03, checkedPart2Row0155Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0155

theorem checkedPart2Row0156Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0156 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0156 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0156Mark00]; decide +kernel

theorem checkedPart2Row0156Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0156 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0156 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0156Mark01]; decide +kernel

theorem checkedPart2Row0156Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0156 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0156 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0156Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0156 : indexedFinalGate seedPart2Row0156 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0156) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0156Mark00, checkedPart2Row0156Mark01, checkedPart2Row0156Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0156

theorem checkedPart2Row0157Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0157 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0157 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0157Mark00]; decide +kernel

theorem checkedPart2Row0157Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0157 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0157 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0157Mark01]; decide +kernel

theorem checkedPart2Row0157Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0157 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0157 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0157Mark02]; decide +kernel

theorem checkedPart2Row0157Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0157 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0157 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0157Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0157 : indexedFinalGate seedPart2Row0157 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0157) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0157Mark00, checkedPart2Row0157Mark01, checkedPart2Row0157Mark02, checkedPart2Row0157Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0157

theorem checkedPart2Row0158Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0158 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0158 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0158Mark00]; decide +kernel

theorem checkedPart2Row0158Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0158 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0158 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0158Mark01]; decide +kernel

theorem checkedPart2Row0158Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0158 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0158 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0158Mark02]; decide +kernel

theorem checkedPart2Row0158Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0158 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0158 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0158Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0158 : indexedFinalGate seedPart2Row0158 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0158) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0158Mark00, checkedPart2Row0158Mark01, checkedPart2Row0158Mark02, checkedPart2Row0158Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0158

theorem checkedPart2Row0159Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0159 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0159 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0159Mark00]; decide +kernel

theorem checkedPart2Row0159Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0159 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0159 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0159Mark01]; decide +kernel

theorem checkedPart2Row0159Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0159 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0159 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0159Mark02]; decide +kernel

theorem checkedPart2Row0159Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0159 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0159 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0159Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0159 : indexedFinalGate seedPart2Row0159 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0159) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0159Mark00, checkedPart2Row0159Mark01, checkedPart2Row0159Mark02, checkedPart2Row0159Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0159

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
