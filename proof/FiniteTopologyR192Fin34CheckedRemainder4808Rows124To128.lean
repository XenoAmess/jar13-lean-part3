module

public import FiniteTopologyR192Fin34PureRemainder4808Rows124To128
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row124Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row124 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row124 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row124Mark00]; decide +kernel

theorem checked4808Row124Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row124 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row124 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row124Mark01]; decide +kernel

theorem checked4808Row124Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row124 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row124 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row124Mark02]; decide +kernel

theorem checked4808Row124Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row124 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row124 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row124Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_124 : indexedFinalGate seed4808Row124 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row124) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row124Mark00, checked4808Row124Mark01, checked4808Row124Mark02, checked4808Row124Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_124

theorem checked4808Row125Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row125 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row125 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row125Mark00]; decide +kernel

theorem checked4808Row125Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row125 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row125 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row125Mark01]; decide +kernel

theorem checked4808Row125Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row125 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row125 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row125Mark02]; decide +kernel

theorem checked4808Row125Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row125 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row125 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row125Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_125 : indexedFinalGate seed4808Row125 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row125) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row125Mark00, checked4808Row125Mark01, checked4808Row125Mark02, checked4808Row125Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_125

theorem checked4808Row126Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row126 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row126 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row126Mark00]; decide +kernel

theorem checked4808Row126Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row126 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row126 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row126Mark01]; decide +kernel

theorem checked4808Row126Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row126 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row126 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row126Mark02]; decide +kernel

theorem checked4808Row126Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row126 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row126 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row126Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_126 : indexedFinalGate seed4808Row126 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row126) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row126Mark00, checked4808Row126Mark01, checked4808Row126Mark02, checked4808Row126Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_126

theorem checked4808Row127Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row127 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row127 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row127Mark00]; decide +kernel

theorem checked4808Row127Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row127 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row127 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row127Mark01]; decide +kernel

theorem checked4808Row127Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row127 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row127 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row127Mark02]; decide +kernel

theorem checked4808Row127Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row127 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row127 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row127Mark03]; decide +kernel

theorem checked4808Row127Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row127 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row127 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row127Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_127 : indexedFinalGate seed4808Row127 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row127) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row127Mark00, checked4808Row127Mark01, checked4808Row127Mark02, checked4808Row127Mark03, checked4808Row127Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_127

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
