module

public import FiniteTopologyR192Fin34PureRemainder4808Rows060To064
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row060Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row060 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row060 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row060Mark00]; decide +kernel

theorem checked4808Row060Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row060 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row060 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row060Mark01]; decide +kernel

theorem checked4808Row060Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row060 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row060 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row060Mark02]; decide +kernel

theorem checked4808Row060Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row060 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row060 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row060Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_060 : indexedFinalGate seed4808Row060 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row060) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row060Mark00, checked4808Row060Mark01, checked4808Row060Mark02, checked4808Row060Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_060

theorem checked4808Row061Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row061 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row061 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row061Mark00]; decide +kernel

theorem checked4808Row061Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row061 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row061 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row061Mark01]; decide +kernel

theorem checked4808Row061Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row061 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row061 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row061Mark02]; decide +kernel

theorem checked4808Row061Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row061 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row061 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row061Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_061 : indexedFinalGate seed4808Row061 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row061) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row061Mark00, checked4808Row061Mark01, checked4808Row061Mark02, checked4808Row061Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_061

theorem checked4808Row062Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row062 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row062 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row062Mark00]; decide +kernel

theorem checked4808Row062Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row062 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row062 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row062Mark01]; decide +kernel

theorem checked4808Row062Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row062 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row062 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row062Mark02]; decide +kernel

theorem checked4808Row062Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row062 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row062 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row062Mark03]; decide +kernel

theorem checked4808Row062Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row062 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row062 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row062Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_062 : indexedFinalGate seed4808Row062 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row062) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row062Mark00, checked4808Row062Mark01, checked4808Row062Mark02, checked4808Row062Mark03, checked4808Row062Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_062

theorem checked4808Row063Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row063 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row063 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row063Mark00]; decide +kernel

theorem checked4808Row063Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row063 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row063 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row063Mark01]; decide +kernel

theorem checked4808Row063Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row063 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row063 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row063Mark02]; decide +kernel

theorem checked4808Row063Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row063 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row063 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row063Mark03]; decide +kernel

theorem checked4808Row063Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row063 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row063 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row063Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_063 : indexedFinalGate seed4808Row063 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row063) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row063Mark00, checked4808Row063Mark01, checked4808Row063Mark02, checked4808Row063Mark03, checked4808Row063Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_063

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
