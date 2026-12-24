module

public import FiniteTopologyR192Fin34PureRemainder4808Rows096To100
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row096Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row096 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row096 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row096Mark00]; decide +kernel

theorem checked4808Row096Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row096 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row096 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row096Mark01]; decide +kernel

theorem checked4808Row096Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row096 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row096 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row096Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_096 : indexedFinalGate seed4808Row096 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row096) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row096Mark00, checked4808Row096Mark01, checked4808Row096Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_096

theorem checked4808Row097Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row097 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row097 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row097Mark00]; decide +kernel

theorem checked4808Row097Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row097 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row097 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row097Mark01]; decide +kernel

theorem checked4808Row097Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row097 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row097 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row097Mark02]; decide +kernel

theorem checked4808Row097Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row097 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row097 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row097Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_097 : indexedFinalGate seed4808Row097 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row097) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row097Mark00, checked4808Row097Mark01, checked4808Row097Mark02, checked4808Row097Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_097

theorem checked4808Row098Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row098 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row098 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row098Mark00]; decide +kernel

theorem checked4808Row098Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row098 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row098 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row098Mark01]; decide +kernel

theorem checked4808Row098Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row098 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row098 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row098Mark02]; decide +kernel

theorem checked4808Row098Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row098 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row098 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row098Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_098 : indexedFinalGate seed4808Row098 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row098) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row098Mark00, checked4808Row098Mark01, checked4808Row098Mark02, checked4808Row098Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_098

theorem checked4808Row099Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row099 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row099 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row099Mark00]; decide +kernel

theorem checked4808Row099Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row099 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row099 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row099Mark01]; decide +kernel

theorem checked4808Row099Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row099 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row099 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row099Mark02]; decide +kernel

theorem checked4808Row099Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row099 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row099 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row099Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_099 : indexedFinalGate seed4808Row099 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row099) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row099Mark00, checked4808Row099Mark01, checked4808Row099Mark02, checked4808Row099Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_099

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
