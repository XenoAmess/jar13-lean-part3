module

public import FiniteTopologyR192Fin34PureRemainder4808Rows168To172
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row168Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row168 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row168 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row168Mark00]; decide +kernel

theorem checked4808Row168Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row168 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row168 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row168Mark01]; decide +kernel

theorem checked4808Row168Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row168 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row168 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row168Mark02]; decide +kernel

theorem checked4808Row168Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row168 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row168 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row168Mark03]; decide +kernel

theorem checked4808Row168Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row168 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row168 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row168Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_168 : indexedFinalGate seed4808Row168 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row168) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row168Mark00, checked4808Row168Mark01, checked4808Row168Mark02, checked4808Row168Mark03, checked4808Row168Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_168

theorem checked4808Row169Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row169 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row169 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row169Mark00]; decide +kernel

theorem checked4808Row169Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row169 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row169 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row169Mark01]; decide +kernel

theorem checked4808Row169Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row169 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row169 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row169Mark02]; decide +kernel

theorem checked4808Row169Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row169 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row169 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row169Mark03]; decide +kernel

theorem checked4808Row169Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row169 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row169 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row169Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_169 : indexedFinalGate seed4808Row169 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row169) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row169Mark00, checked4808Row169Mark01, checked4808Row169Mark02, checked4808Row169Mark03, checked4808Row169Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_169

theorem checked4808Row170Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row170 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row170 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row170Mark00]; decide +kernel

theorem checked4808Row170Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row170 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row170 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row170Mark01]; decide +kernel

theorem checked4808Row170Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row170 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row170 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row170Mark02]; decide +kernel

theorem checked4808Row170Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row170 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row170 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row170Mark03]; decide +kernel

theorem checked4808Row170Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row170 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row170 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row170Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_170 : indexedFinalGate seed4808Row170 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row170) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row170Mark00, checked4808Row170Mark01, checked4808Row170Mark02, checked4808Row170Mark03, checked4808Row170Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_170

theorem checked4808Row171Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row171 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row171 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row171Mark00]; decide +kernel

theorem checked4808Row171Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row171 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row171 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row171Mark01]; decide +kernel

theorem checked4808Row171Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row171 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row171 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row171Mark02]; decide +kernel

theorem checked4808Row171Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row171 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row171 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row171Mark03]; decide +kernel

theorem checked4808Row171Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row171 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row171 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row171Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_171 : indexedFinalGate seed4808Row171 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row171) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row171Mark00, checked4808Row171Mark01, checked4808Row171Mark02, checked4808Row171Mark03, checked4808Row171Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_171

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
