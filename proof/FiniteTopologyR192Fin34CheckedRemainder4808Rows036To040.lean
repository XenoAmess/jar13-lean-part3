module

public import FiniteTopologyR192Fin34PureRemainder4808Rows036To040
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row036Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row036 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row036 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row036Mark00]; decide +kernel

theorem checked4808Row036Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row036 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row036 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row036Mark01]; decide +kernel

theorem checked4808Row036Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row036 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row036 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row036Mark02]; decide +kernel

theorem checked4808Row036Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row036 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row036 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row036Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_036 : indexedFinalGate seed4808Row036 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row036) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row036Mark00, checked4808Row036Mark01, checked4808Row036Mark02, checked4808Row036Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_036

theorem checked4808Row037Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row037 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row037 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row037Mark00]; decide +kernel

theorem checked4808Row037Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row037 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row037 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row037Mark01]; decide +kernel

theorem checked4808Row037Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row037 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row037 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row037Mark02]; decide +kernel

theorem checked4808Row037Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row037 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row037 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row037Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_037 : indexedFinalGate seed4808Row037 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row037) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row037Mark00, checked4808Row037Mark01, checked4808Row037Mark02, checked4808Row037Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_037

theorem checked4808Row038Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row038 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row038 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row038Mark00]; decide +kernel

theorem checked4808Row038Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row038 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row038 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row038Mark01]; decide +kernel

theorem checked4808Row038Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row038 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row038 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row038Mark02]; decide +kernel

theorem checked4808Row038Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row038 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row038 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row038Mark03]; decide +kernel

theorem checked4808Row038Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row038 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row038 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row038Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_038 : indexedFinalGate seed4808Row038 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row038) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row038Mark00, checked4808Row038Mark01, checked4808Row038Mark02, checked4808Row038Mark03, checked4808Row038Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_038

theorem checked4808Row039Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row039 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row039 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row039Mark00]; decide +kernel

theorem checked4808Row039Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row039 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row039 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row039Mark01]; decide +kernel

theorem checked4808Row039Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row039 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row039 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row039Mark02]; decide +kernel

theorem checked4808Row039Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row039 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row039 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row039Mark03]; decide +kernel

theorem checked4808Row039Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row039 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row039 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row039Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_039 : indexedFinalGate seed4808Row039 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row039) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row039Mark00, checked4808Row039Mark01, checked4808Row039Mark02, checked4808Row039Mark03, checked4808Row039Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_039

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
