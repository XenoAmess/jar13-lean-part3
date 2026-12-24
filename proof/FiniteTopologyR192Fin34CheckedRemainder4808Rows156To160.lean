module

public import FiniteTopologyR192Fin34PureRemainder4808Rows156To160
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row156Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row156 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row156 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row156Mark00]; decide +kernel

theorem checked4808Row156Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row156 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row156 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row156Mark01]; decide +kernel

theorem checked4808Row156Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row156 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row156 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row156Mark02]; decide +kernel

theorem checked4808Row156Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row156 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row156 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row156Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_156 : indexedFinalGate seed4808Row156 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row156) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row156Mark00, checked4808Row156Mark01, checked4808Row156Mark02, checked4808Row156Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_156

theorem checked4808Row157Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row157 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row157 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row157Mark00]; decide +kernel

theorem checked4808Row157Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row157 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row157 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row157Mark01]; decide +kernel

theorem checked4808Row157Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row157 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row157 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row157Mark02]; decide +kernel

theorem checked4808Row157Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row157 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row157 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row157Mark03]; decide +kernel

theorem checked4808Row157Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row157 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row157 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row157Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_157 : indexedFinalGate seed4808Row157 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row157) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row157Mark00, checked4808Row157Mark01, checked4808Row157Mark02, checked4808Row157Mark03, checked4808Row157Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_157

theorem checked4808Row158Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row158 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row158 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row158Mark00]; decide +kernel

theorem checked4808Row158Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row158 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row158 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row158Mark01]; decide +kernel

theorem checked4808Row158Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row158 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row158 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row158Mark02]; decide +kernel

theorem checked4808Row158Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row158 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row158 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row158Mark03]; decide +kernel

theorem checked4808Row158Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row158 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row158 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row158Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_158 : indexedFinalGate seed4808Row158 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row158) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row158Mark00, checked4808Row158Mark01, checked4808Row158Mark02, checked4808Row158Mark03, checked4808Row158Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_158

theorem checked4808Row159Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row159 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row159 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row159Mark00]; decide +kernel

theorem checked4808Row159Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row159 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row159 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row159Mark01]; decide +kernel

theorem checked4808Row159Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row159 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row159 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row159Mark02]; decide +kernel

theorem checked4808Row159Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row159 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row159 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row159Mark03]; decide +kernel

theorem checked4808Row159Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row159 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row159 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row159Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_159 : indexedFinalGate seed4808Row159 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row159) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row159Mark00, checked4808Row159Mark01, checked4808Row159Mark02, checked4808Row159Mark03, checked4808Row159Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_159

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
