module

public import FiniteTopologyR192Fin34PureRemainder4808Rows164To168
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row164Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row164 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row164 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row164Mark00]; decide +kernel

theorem checked4808Row164Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row164 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row164 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row164Mark01]; decide +kernel

theorem checked4808Row164Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row164 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row164 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row164Mark02]; decide +kernel

theorem checked4808Row164Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row164 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row164 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row164Mark03]; decide +kernel

theorem checked4808Row164Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row164 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row164 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row164Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_164 : indexedFinalGate seed4808Row164 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row164) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row164Mark00, checked4808Row164Mark01, checked4808Row164Mark02, checked4808Row164Mark03, checked4808Row164Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_164

theorem checked4808Row165Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row165 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row165 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row165Mark00]; decide +kernel

theorem checked4808Row165Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row165 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row165 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row165Mark01]; decide +kernel

theorem checked4808Row165Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row165 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row165 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row165Mark02]; decide +kernel

theorem checked4808Row165Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row165 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row165 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row165Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_165 : indexedFinalGate seed4808Row165 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row165) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row165Mark00, checked4808Row165Mark01, checked4808Row165Mark02, checked4808Row165Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_165

theorem checked4808Row166Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row166 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row166 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row166Mark00]; decide +kernel

theorem checked4808Row166Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row166 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row166 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row166Mark01]; decide +kernel

theorem checked4808Row166Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row166 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row166 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row166Mark02]; decide +kernel

theorem checked4808Row166Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row166 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row166 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row166Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_166 : indexedFinalGate seed4808Row166 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row166) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row166Mark00, checked4808Row166Mark01, checked4808Row166Mark02, checked4808Row166Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_166

theorem checked4808Row167Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row167 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row167 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row167Mark00]; decide +kernel

theorem checked4808Row167Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row167 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row167 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row167Mark01]; decide +kernel

theorem checked4808Row167Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row167 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row167 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row167Mark02]; decide +kernel

theorem checked4808Row167Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row167 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row167 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row167Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_167 : indexedFinalGate seed4808Row167 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row167) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row167Mark00, checked4808Row167Mark01, checked4808Row167Mark02, checked4808Row167Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_167

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
