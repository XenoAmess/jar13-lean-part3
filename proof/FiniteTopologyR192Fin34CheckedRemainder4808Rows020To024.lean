module

public import FiniteTopologyR192Fin34PureRemainder4808Rows020To024
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row020Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row020 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row020 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row020Mark00]; decide +kernel

theorem checked4808Row020Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row020 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row020 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row020Mark01]; decide +kernel

theorem checked4808Row020Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row020 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row020 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row020Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_020 : indexedFinalGate seed4808Row020 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row020) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row020Mark00, checked4808Row020Mark01, checked4808Row020Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_020

theorem checked4808Row021Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row021 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row021 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row021Mark00]; decide +kernel

theorem checked4808Row021Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row021 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row021 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row021Mark01]; decide +kernel

theorem checked4808Row021Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row021 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row021 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row021Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_021 : indexedFinalGate seed4808Row021 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row021) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row021Mark00, checked4808Row021Mark01, checked4808Row021Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_021

theorem checked4808Row022Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row022 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row022 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row022Mark00]; decide +kernel

theorem checked4808Row022Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row022 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row022 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row022Mark01]; decide +kernel

theorem checked4808Row022Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row022 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row022 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row022Mark02]; decide +kernel

theorem checked4808Row022Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row022 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row022 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row022Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_022 : indexedFinalGate seed4808Row022 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row022) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row022Mark00, checked4808Row022Mark01, checked4808Row022Mark02, checked4808Row022Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_022

theorem checked4808Row023Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row023 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row023 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row023Mark00]; decide +kernel

theorem checked4808Row023Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row023 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row023 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row023Mark01]; decide +kernel

theorem checked4808Row023Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row023 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row023 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row023Mark02]; decide +kernel

theorem checked4808Row023Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row023 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row023 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row023Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_023 : indexedFinalGate seed4808Row023 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row023) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row023Mark00, checked4808Row023Mark01, checked4808Row023Mark02, checked4808Row023Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_023

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
