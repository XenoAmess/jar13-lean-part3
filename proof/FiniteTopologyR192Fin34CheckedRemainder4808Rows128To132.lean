module

public import FiniteTopologyR192Fin34PureRemainder4808Rows128To132
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row128Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row128 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row128 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row128Mark00]; decide +kernel

theorem checked4808Row128Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row128 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row128 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row128Mark01]; decide +kernel

theorem checked4808Row128Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row128 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row128 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row128Mark02]; decide +kernel

theorem checked4808Row128Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row128 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row128 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row128Mark03]; decide +kernel

theorem checked4808Row128Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row128 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row128 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row128Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_128 : indexedFinalGate seed4808Row128 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row128) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row128Mark00, checked4808Row128Mark01, checked4808Row128Mark02, checked4808Row128Mark03, checked4808Row128Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_128

theorem checked4808Row129Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row129 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row129 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row129Mark00]; decide +kernel

theorem checked4808Row129Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row129 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row129 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row129Mark01]; decide +kernel

theorem checked4808Row129Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row129 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row129 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row129Mark02]; decide +kernel

theorem checked4808Row129Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row129 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row129 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row129Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_129 : indexedFinalGate seed4808Row129 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row129) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row129Mark00, checked4808Row129Mark01, checked4808Row129Mark02, checked4808Row129Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_129

theorem checked4808Row130Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row130 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row130 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row130Mark00]; decide +kernel

theorem checked4808Row130Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row130 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row130 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row130Mark01]; decide +kernel

theorem checked4808Row130Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row130 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row130 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row130Mark02]; decide +kernel

theorem checked4808Row130Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row130 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row130 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row130Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_130 : indexedFinalGate seed4808Row130 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row130) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row130Mark00, checked4808Row130Mark01, checked4808Row130Mark02, checked4808Row130Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_130

theorem checked4808Row131Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row131 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row131 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row131Mark00]; decide +kernel

theorem checked4808Row131Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row131 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row131 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row131Mark01]; decide +kernel

theorem checked4808Row131Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row131 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row131 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row131Mark02]; decide +kernel

theorem checked4808Row131Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row131 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row131 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row131Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_131 : indexedFinalGate seed4808Row131 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row131) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row131Mark00, checked4808Row131Mark01, checked4808Row131Mark02, checked4808Row131Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_131

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
