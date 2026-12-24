module

public import FiniteTopologyR192Fin34PureRemainder4808Rows152To156
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row152Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row152 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row152 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row152Mark00]; decide +kernel

theorem checked4808Row152Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row152 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row152 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row152Mark01]; decide +kernel

theorem checked4808Row152Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row152 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row152 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row152Mark02]; decide +kernel

theorem checked4808Row152Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row152 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row152 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row152Mark03]; decide +kernel

theorem checked4808Row152Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row152 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row152 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row152Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_152 : indexedFinalGate seed4808Row152 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row152) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row152Mark00, checked4808Row152Mark01, checked4808Row152Mark02, checked4808Row152Mark03, checked4808Row152Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_152

theorem checked4808Row153Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row153 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row153 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row153Mark00]; decide +kernel

theorem checked4808Row153Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row153 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row153 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row153Mark01]; decide +kernel

theorem checked4808Row153Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row153 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row153 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row153Mark02]; decide +kernel

theorem checked4808Row153Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row153 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row153 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row153Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_153 : indexedFinalGate seed4808Row153 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row153) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row153Mark00, checked4808Row153Mark01, checked4808Row153Mark02, checked4808Row153Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_153

theorem checked4808Row154Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row154 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row154 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row154Mark00]; decide +kernel

theorem checked4808Row154Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row154 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row154 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row154Mark01]; decide +kernel

theorem checked4808Row154Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row154 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row154 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row154Mark02]; decide +kernel

theorem checked4808Row154Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row154 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row154 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row154Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_154 : indexedFinalGate seed4808Row154 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row154) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row154Mark00, checked4808Row154Mark01, checked4808Row154Mark02, checked4808Row154Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_154

theorem checked4808Row155Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row155 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row155 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row155Mark00]; decide +kernel

theorem checked4808Row155Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row155 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row155 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row155Mark01]; decide +kernel

theorem checked4808Row155Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row155 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row155 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row155Mark02]; decide +kernel

theorem checked4808Row155Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row155 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row155 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row155Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_155 : indexedFinalGate seed4808Row155 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row155) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row155Mark00, checked4808Row155Mark01, checked4808Row155Mark02, checked4808Row155Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_155

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
