module

public import FiniteTopologyR192Fin34PureRemainder4808Rows016To020
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row016Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row016 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row016 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row016Mark00]; decide +kernel

theorem checked4808Row016Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row016 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row016 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row016Mark01]; decide +kernel

theorem checked4808Row016Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row016 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row016 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row016Mark02]; decide +kernel

theorem checked4808Row016Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row016 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row016 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row016Mark03]; decide +kernel

theorem checked4808Row016Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row016 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row016 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row016Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_016 : indexedFinalGate seed4808Row016 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row016) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row016Mark00, checked4808Row016Mark01, checked4808Row016Mark02, checked4808Row016Mark03, checked4808Row016Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_016

theorem checked4808Row017Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row017 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row017 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row017Mark00]; decide +kernel

theorem checked4808Row017Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row017 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row017 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row017Mark01]; decide +kernel

theorem checked4808Row017Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row017 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row017 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row017Mark02]; decide +kernel

theorem checked4808Row017Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row017 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row017 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row017Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_017 : indexedFinalGate seed4808Row017 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row017) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row017Mark00, checked4808Row017Mark01, checked4808Row017Mark02, checked4808Row017Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_017

theorem checked4808Row018Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row018 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row018 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row018Mark00]; decide +kernel

theorem checked4808Row018Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row018 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row018 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row018Mark01]; decide +kernel

theorem checked4808Row018Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row018 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row018 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row018Mark02]; decide +kernel

theorem checked4808Row018Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row018 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row018 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row018Mark03]; decide +kernel

theorem checked4808Row018Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row018 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row018 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row018Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_018 : indexedFinalGate seed4808Row018 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row018) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row018Mark00, checked4808Row018Mark01, checked4808Row018Mark02, checked4808Row018Mark03, checked4808Row018Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_018

theorem checked4808Row019Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row019 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row019 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row019Mark00]; decide +kernel

theorem checked4808Row019Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row019 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row019 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row019Mark01]; decide +kernel

theorem checked4808Row019Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row019 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row019 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row019Mark02]; decide +kernel

theorem checked4808Row019Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row019 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row019 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row019Mark03]; decide +kernel

theorem checked4808Row019Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row019 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row019 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row019Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_019 : indexedFinalGate seed4808Row019 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row019) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row019Mark00, checked4808Row019Mark01, checked4808Row019Mark02, checked4808Row019Mark03, checked4808Row019Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_019

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
