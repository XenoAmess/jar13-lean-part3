module

public import FiniteTopologyR192Fin34PureRemainder4808Rows056To060
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row056Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row056 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row056 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row056Mark00]; decide +kernel

theorem checked4808Row056Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row056 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row056 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row056Mark01]; decide +kernel

theorem checked4808Row056Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row056 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row056 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row056Mark02]; decide +kernel

theorem checked4808Row056Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row056 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row056 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row056Mark03]; decide +kernel

theorem checked4808Row056Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row056 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row056 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row056Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_056 : indexedFinalGate seed4808Row056 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row056) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row056Mark00, checked4808Row056Mark01, checked4808Row056Mark02, checked4808Row056Mark03, checked4808Row056Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_056

theorem checked4808Row057Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row057 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row057 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row057Mark00]; decide +kernel

theorem checked4808Row057Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row057 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row057 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row057Mark01]; decide +kernel

theorem checked4808Row057Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row057 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row057 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row057Mark02]; decide +kernel

theorem checked4808Row057Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row057 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row057 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row057Mark03]; decide +kernel

theorem checked4808Row057Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row057 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row057 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row057Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_057 : indexedFinalGate seed4808Row057 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row057) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row057Mark00, checked4808Row057Mark01, checked4808Row057Mark02, checked4808Row057Mark03, checked4808Row057Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_057

theorem checked4808Row058Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row058 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row058 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row058Mark00]; decide +kernel

theorem checked4808Row058Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row058 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row058 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row058Mark01]; decide +kernel

theorem checked4808Row058Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row058 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row058 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row058Mark02]; decide +kernel

theorem checked4808Row058Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row058 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row058 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row058Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_058 : indexedFinalGate seed4808Row058 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row058) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row058Mark00, checked4808Row058Mark01, checked4808Row058Mark02, checked4808Row058Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_058

theorem checked4808Row059Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row059 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row059 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row059Mark00]; decide +kernel

theorem checked4808Row059Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row059 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row059 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row059Mark01]; decide +kernel

theorem checked4808Row059Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row059 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row059 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row059Mark02]; decide +kernel

theorem checked4808Row059Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row059 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row059 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row059Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_059 : indexedFinalGate seed4808Row059 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row059) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row059Mark00, checked4808Row059Mark01, checked4808Row059Mark02, checked4808Row059Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_059

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
