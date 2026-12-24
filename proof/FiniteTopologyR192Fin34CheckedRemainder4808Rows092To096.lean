module

public import FiniteTopologyR192Fin34PureRemainder4808Rows092To096
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row092Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row092 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row092 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row092Mark00]; decide +kernel

theorem checked4808Row092Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row092 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row092 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row092Mark01]; decide +kernel

theorem checked4808Row092Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row092 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row092 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row092Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_092 : indexedFinalGate seed4808Row092 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row092) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row092Mark00, checked4808Row092Mark01, checked4808Row092Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_092

theorem checked4808Row093Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row093 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row093 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row093Mark00]; decide +kernel

theorem checked4808Row093Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row093 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row093 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row093Mark01]; decide +kernel

theorem checked4808Row093Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row093 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row093 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row093Mark02]; decide +kernel

theorem checked4808Row093Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row093 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row093 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row093Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_093 : indexedFinalGate seed4808Row093 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row093) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row093Mark00, checked4808Row093Mark01, checked4808Row093Mark02, checked4808Row093Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_093

theorem checked4808Row094Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row094 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row094 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row094Mark00]; decide +kernel

theorem checked4808Row094Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row094 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row094 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row094Mark01]; decide +kernel

theorem checked4808Row094Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row094 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row094 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row094Mark02]; decide +kernel

theorem checked4808Row094Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row094 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row094 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row094Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_094 : indexedFinalGate seed4808Row094 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row094) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row094Mark00, checked4808Row094Mark01, checked4808Row094Mark02, checked4808Row094Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_094

theorem checked4808Row095Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row095 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row095 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row095Mark00]; decide +kernel

theorem checked4808Row095Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row095 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row095 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row095Mark01]; decide +kernel

theorem checked4808Row095Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row095 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row095 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row095Mark02]; decide +kernel

theorem checked4808Row095Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row095 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row095 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row095Mark03]; decide +kernel

theorem checked4808Row095Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row095 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row095 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row095Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_095 : indexedFinalGate seed4808Row095 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row095) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row095Mark00, checked4808Row095Mark01, checked4808Row095Mark02, checked4808Row095Mark03, checked4808Row095Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_095

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
