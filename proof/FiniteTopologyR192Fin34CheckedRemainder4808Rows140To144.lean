module

public import FiniteTopologyR192Fin34PureRemainder4808Rows140To144
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row140Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row140 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row140 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row140Mark00]; decide +kernel

theorem checked4808Row140Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row140 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row140 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row140Mark01]; decide +kernel

theorem checked4808Row140Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row140 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row140 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row140Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_140 : indexedFinalGate seed4808Row140 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row140) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row140Mark00, checked4808Row140Mark01, checked4808Row140Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_140

theorem checked4808Row141Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row141 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row141 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row141Mark00]; decide +kernel

theorem checked4808Row141Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row141 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row141 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row141Mark01]; decide +kernel

theorem checked4808Row141Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row141 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row141 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row141Mark02]; decide +kernel

theorem checked4808Row141Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row141 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row141 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row141Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_141 : indexedFinalGate seed4808Row141 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row141) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row141Mark00, checked4808Row141Mark01, checked4808Row141Mark02, checked4808Row141Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_141

theorem checked4808Row142Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row142 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row142 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row142Mark00]; decide +kernel

theorem checked4808Row142Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row142 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row142 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row142Mark01]; decide +kernel

theorem checked4808Row142Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row142 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row142 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row142Mark02]; decide +kernel

theorem checked4808Row142Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row142 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row142 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row142Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_142 : indexedFinalGate seed4808Row142 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row142) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row142Mark00, checked4808Row142Mark01, checked4808Row142Mark02, checked4808Row142Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_142

theorem checked4808Row143Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row143 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row143 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row143Mark00]; decide +kernel

theorem checked4808Row143Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row143 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row143 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row143Mark01]; decide +kernel

theorem checked4808Row143Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row143 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row143 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row143Mark02]; decide +kernel

theorem checked4808Row143Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row143 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row143 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row143Mark03]; decide +kernel

theorem checked4808Row143Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row143 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row143 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row143Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_143 : indexedFinalGate seed4808Row143 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row143) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row143Mark00, checked4808Row143Mark01, checked4808Row143Mark02, checked4808Row143Mark03, checked4808Row143Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_143

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
