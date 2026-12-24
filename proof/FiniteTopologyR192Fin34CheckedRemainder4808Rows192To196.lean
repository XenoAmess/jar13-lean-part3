module

public import FiniteTopologyR192Fin34PureRemainder4808Rows192To196
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row192Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row192 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row192 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row192Mark00]; decide +kernel

theorem checked4808Row192Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row192 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row192 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row192Mark01]; decide +kernel

theorem checked4808Row192Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row192 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row192 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row192Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_192 : indexedFinalGate seed4808Row192 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row192) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row192Mark00, checked4808Row192Mark01, checked4808Row192Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_192

theorem checked4808Row193Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row193 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row193 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row193Mark00]; decide +kernel

theorem checked4808Row193Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row193 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row193 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row193Mark01]; decide +kernel

theorem checked4808Row193Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row193 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row193 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row193Mark02]; decide +kernel

theorem checked4808Row193Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row193 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row193 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row193Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_193 : indexedFinalGate seed4808Row193 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row193) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row193Mark00, checked4808Row193Mark01, checked4808Row193Mark02, checked4808Row193Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_193

theorem checked4808Row194Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row194 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row194 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row194Mark00]; decide +kernel

theorem checked4808Row194Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row194 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row194 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row194Mark01]; decide +kernel

theorem checked4808Row194Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row194 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row194 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row194Mark02]; decide +kernel

theorem checked4808Row194Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row194 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row194 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row194Mark03]; decide +kernel

theorem checked4808Row194Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row194 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row194 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row194Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_194 : indexedFinalGate seed4808Row194 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row194) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row194Mark00, checked4808Row194Mark01, checked4808Row194Mark02, checked4808Row194Mark03, checked4808Row194Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_194

theorem checked4808Row195Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row195 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row195 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row195Mark00]; decide +kernel

theorem checked4808Row195Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row195 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row195 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row195Mark01]; decide +kernel

theorem checked4808Row195Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row195 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row195 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row195Mark02]; decide +kernel

theorem checked4808Row195Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row195 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row195 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row195Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_195 : indexedFinalGate seed4808Row195 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row195) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row195Mark00, checked4808Row195Mark01, checked4808Row195Mark02, checked4808Row195Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_195

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
