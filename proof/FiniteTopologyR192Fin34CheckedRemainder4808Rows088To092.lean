module

public import FiniteTopologyR192Fin34PureRemainder4808Rows088To092
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row088Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row088 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row088 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row088Mark00]; decide +kernel

theorem checked4808Row088Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row088 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row088 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row088Mark01]; decide +kernel

theorem checked4808Row088Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row088 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row088 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row088Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_088 : indexedFinalGate seed4808Row088 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row088) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row088Mark00, checked4808Row088Mark01, checked4808Row088Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_088

theorem checked4808Row089Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row089 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row089 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row089Mark00]; decide +kernel

theorem checked4808Row089Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row089 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row089 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row089Mark01]; decide +kernel

theorem checked4808Row089Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row089 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row089 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row089Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_089 : indexedFinalGate seed4808Row089 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row089) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row089Mark00, checked4808Row089Mark01, checked4808Row089Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_089

theorem checked4808Row090Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row090 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row090 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row090Mark00]; decide +kernel

theorem checked4808Row090Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row090 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row090 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row090Mark01]; decide +kernel

theorem checked4808Row090Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row090 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row090 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row090Mark02]; decide +kernel

theorem checked4808Row090Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row090 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row090 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row090Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_090 : indexedFinalGate seed4808Row090 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row090) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row090Mark00, checked4808Row090Mark01, checked4808Row090Mark02, checked4808Row090Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_090

theorem checked4808Row091Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row091 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row091 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row091Mark00]; decide +kernel

theorem checked4808Row091Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row091 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row091 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row091Mark01]; decide +kernel

theorem checked4808Row091Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row091 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row091 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row091Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_091 : indexedFinalGate seed4808Row091 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row091) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row091Mark00, checked4808Row091Mark01, checked4808Row091Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_091

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
