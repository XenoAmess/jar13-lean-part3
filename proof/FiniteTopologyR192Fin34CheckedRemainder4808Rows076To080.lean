module

public import FiniteTopologyR192Fin34PureRemainder4808Rows076To080
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row076Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row076 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row076 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row076Mark00]; decide +kernel

theorem checked4808Row076Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row076 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row076 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row076Mark01]; decide +kernel

theorem checked4808Row076Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row076 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row076 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row076Mark02]; decide +kernel

theorem checked4808Row076Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row076 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row076 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row076Mark03]; decide +kernel

theorem checked4808Row076Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row076 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row076 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row076Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_076 : indexedFinalGate seed4808Row076 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row076) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row076Mark00, checked4808Row076Mark01, checked4808Row076Mark02, checked4808Row076Mark03, checked4808Row076Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_076

theorem checked4808Row077Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row077 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row077 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row077Mark00]; decide +kernel

theorem checked4808Row077Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row077 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row077 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row077Mark01]; decide +kernel

theorem checked4808Row077Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row077 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row077 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row077Mark02]; decide +kernel

theorem checked4808Row077Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row077 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row077 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row077Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_077 : indexedFinalGate seed4808Row077 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row077) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row077Mark00, checked4808Row077Mark01, checked4808Row077Mark02, checked4808Row077Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_077

theorem checked4808Row078Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row078 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row078 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row078Mark00]; decide +kernel

theorem checked4808Row078Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row078 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row078 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row078Mark01]; decide +kernel

theorem checked4808Row078Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row078 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row078 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row078Mark02]; decide +kernel

theorem checked4808Row078Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row078 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row078 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row078Mark03]; decide +kernel

theorem checked4808Row078Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row078 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row078 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row078Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_078 : indexedFinalGate seed4808Row078 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row078) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row078Mark00, checked4808Row078Mark01, checked4808Row078Mark02, checked4808Row078Mark03, checked4808Row078Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_078

theorem checked4808Row079Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row079 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row079 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row079Mark00]; decide +kernel

theorem checked4808Row079Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row079 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row079 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row079Mark01]; decide +kernel

theorem checked4808Row079Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row079 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row079 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row079Mark02]; decide +kernel

theorem checked4808Row079Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row079 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row079 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row079Mark03]; decide +kernel

theorem checked4808Row079Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row079 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row079 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row079Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_079 : indexedFinalGate seed4808Row079 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row079) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row079Mark00, checked4808Row079Mark01, checked4808Row079Mark02, checked4808Row079Mark03, checked4808Row079Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_079

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
