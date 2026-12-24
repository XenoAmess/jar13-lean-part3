module

public import FiniteTopologyR192Fin34PureRemainder4808Rows028To032
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row028Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row028 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row028 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row028Mark00]; decide +kernel

theorem checked4808Row028Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row028 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row028 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row028Mark01]; decide +kernel

theorem checked4808Row028Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row028 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row028 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row028Mark02]; decide +kernel

theorem checked4808Row028Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row028 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row028 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row028Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_028 : indexedFinalGate seed4808Row028 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row028) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row028Mark00, checked4808Row028Mark01, checked4808Row028Mark02, checked4808Row028Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_028

theorem checked4808Row029Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row029 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row029 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row029Mark00]; decide +kernel

theorem checked4808Row029Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row029 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row029 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row029Mark01]; decide +kernel

theorem checked4808Row029Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row029 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row029 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row029Mark02]; decide +kernel

theorem checked4808Row029Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row029 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row029 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row029Mark03]; decide +kernel

theorem checked4808Row029Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row029 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row029 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row029Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_029 : indexedFinalGate seed4808Row029 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row029) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row029Mark00, checked4808Row029Mark01, checked4808Row029Mark02, checked4808Row029Mark03, checked4808Row029Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_029

theorem checked4808Row030Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row030 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row030 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row030Mark00]; decide +kernel

theorem checked4808Row030Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row030 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row030 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row030Mark01]; decide +kernel

theorem checked4808Row030Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row030 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row030 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row030Mark02]; decide +kernel

theorem checked4808Row030Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row030 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row030 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row030Mark03]; decide +kernel

theorem checked4808Row030Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row030 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row030 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row030Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_030 : indexedFinalGate seed4808Row030 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row030) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row030Mark00, checked4808Row030Mark01, checked4808Row030Mark02, checked4808Row030Mark03, checked4808Row030Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_030

theorem checked4808Row031Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row031 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row031 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row031Mark00]; decide +kernel

theorem checked4808Row031Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row031 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row031 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row031Mark01]; decide +kernel

theorem checked4808Row031Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row031 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row031 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row031Mark02]; decide +kernel

theorem checked4808Row031Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row031 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row031 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row031Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_031 : indexedFinalGate seed4808Row031 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row031) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row031Mark00, checked4808Row031Mark01, checked4808Row031Mark02, checked4808Row031Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_031

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
