module

public import FiniteTopologyR192Fin34PureRemainder4808Rows072To076
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row072Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row072 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row072 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row072Mark00]; decide +kernel

theorem checked4808Row072Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row072 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row072 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row072Mark01]; decide +kernel

theorem checked4808Row072Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row072 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row072 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row072Mark02]; decide +kernel

theorem checked4808Row072Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row072 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row072 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row072Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_072 : indexedFinalGate seed4808Row072 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row072) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row072Mark00, checked4808Row072Mark01, checked4808Row072Mark02, checked4808Row072Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_072

theorem checked4808Row073Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row073 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row073 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row073Mark00]; decide +kernel

theorem checked4808Row073Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row073 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row073 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row073Mark01]; decide +kernel

theorem checked4808Row073Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row073 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row073 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row073Mark02]; decide +kernel

theorem checked4808Row073Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row073 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row073 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row073Mark03]; decide +kernel

theorem checked4808Row073Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row073 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row073 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row073Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_073 : indexedFinalGate seed4808Row073 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row073) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row073Mark00, checked4808Row073Mark01, checked4808Row073Mark02, checked4808Row073Mark03, checked4808Row073Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_073

theorem checked4808Row074Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row074 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row074 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row074Mark00]; decide +kernel

theorem checked4808Row074Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row074 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row074 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row074Mark01]; decide +kernel

theorem checked4808Row074Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row074 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row074 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row074Mark02]; decide +kernel

theorem checked4808Row074Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row074 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row074 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row074Mark03]; decide +kernel

theorem checked4808Row074Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row074 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row074 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row074Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_074 : indexedFinalGate seed4808Row074 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row074) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row074Mark00, checked4808Row074Mark01, checked4808Row074Mark02, checked4808Row074Mark03, checked4808Row074Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_074

theorem checked4808Row075Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row075 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row075 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row075Mark00]; decide +kernel

theorem checked4808Row075Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row075 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row075 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row075Mark01]; decide +kernel

theorem checked4808Row075Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row075 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row075 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row075Mark02]; decide +kernel

theorem checked4808Row075Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row075 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row075 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row075Mark03]; decide +kernel

theorem checked4808Row075Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row075 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row075 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row075Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_075 : indexedFinalGate seed4808Row075 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row075) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row075Mark00, checked4808Row075Mark01, checked4808Row075Mark02, checked4808Row075Mark03, checked4808Row075Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_075

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
