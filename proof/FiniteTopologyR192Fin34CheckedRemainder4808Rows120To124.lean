module

public import FiniteTopologyR192Fin34PureRemainder4808Rows120To124
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row120Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row120 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row120 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row120Mark00]; decide +kernel

theorem checked4808Row120Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row120 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row120 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row120Mark01]; decide +kernel

theorem checked4808Row120Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row120 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row120 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row120Mark02]; decide +kernel

theorem checked4808Row120Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row120 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row120 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row120Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_120 : indexedFinalGate seed4808Row120 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row120) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row120Mark00, checked4808Row120Mark01, checked4808Row120Mark02, checked4808Row120Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_120

theorem checked4808Row121Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row121 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row121 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row121Mark00]; decide +kernel

theorem checked4808Row121Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row121 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row121 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row121Mark01]; decide +kernel

theorem checked4808Row121Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row121 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row121 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row121Mark02]; decide +kernel

theorem checked4808Row121Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row121 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row121 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row121Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_121 : indexedFinalGate seed4808Row121 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row121) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row121Mark00, checked4808Row121Mark01, checked4808Row121Mark02, checked4808Row121Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_121

theorem checked4808Row122Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row122 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row122 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row122Mark00]; decide +kernel

theorem checked4808Row122Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row122 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row122 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row122Mark01]; decide +kernel

theorem checked4808Row122Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row122 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row122 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row122Mark02]; decide +kernel

theorem checked4808Row122Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row122 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row122 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row122Mark03]; decide +kernel

theorem checked4808Row122Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row122 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row122 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row122Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_122 : indexedFinalGate seed4808Row122 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row122) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row122Mark00, checked4808Row122Mark01, checked4808Row122Mark02, checked4808Row122Mark03, checked4808Row122Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_122

theorem checked4808Row123Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row123 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row123 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row123Mark00]; decide +kernel

theorem checked4808Row123Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row123 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row123 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row123Mark01]; decide +kernel

theorem checked4808Row123Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row123 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row123 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row123Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_123 : indexedFinalGate seed4808Row123 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row123) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row123Mark00, checked4808Row123Mark01, checked4808Row123Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_123

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
