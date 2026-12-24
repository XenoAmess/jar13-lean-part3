module

public import FiniteTopologyR192Fin34PureRemainder4808Rows100To104
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row100Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row100 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row100 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row100Mark00]; decide +kernel

theorem checked4808Row100Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row100 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row100 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row100Mark01]; decide +kernel

theorem checked4808Row100Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row100 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row100 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row100Mark02]; decide +kernel

theorem checked4808Row100Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row100 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row100 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row100Mark03]; decide +kernel

theorem checked4808Row100Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row100 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row100 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row100Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_100 : indexedFinalGate seed4808Row100 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row100) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row100Mark00, checked4808Row100Mark01, checked4808Row100Mark02, checked4808Row100Mark03, checked4808Row100Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_100

theorem checked4808Row101Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row101 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row101 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row101Mark00]; decide +kernel

theorem checked4808Row101Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row101 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row101 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row101Mark01]; decide +kernel

theorem checked4808Row101Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row101 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row101 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row101Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_101 : indexedFinalGate seed4808Row101 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row101) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row101Mark00, checked4808Row101Mark01, checked4808Row101Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_101

theorem checked4808Row102Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row102 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row102 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row102Mark00]; decide +kernel

theorem checked4808Row102Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row102 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row102 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row102Mark01]; decide +kernel

theorem checked4808Row102Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row102 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row102 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row102Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_102 : indexedFinalGate seed4808Row102 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row102) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row102Mark00, checked4808Row102Mark01, checked4808Row102Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_102

theorem checked4808Row103Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row103 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row103 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row103Mark00]; decide +kernel

theorem checked4808Row103Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row103 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row103 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row103Mark01]; decide +kernel

theorem checked4808Row103Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row103 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row103 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row103Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_103 : indexedFinalGate seed4808Row103 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row103) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row103Mark00, checked4808Row103Mark01, checked4808Row103Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_103

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
