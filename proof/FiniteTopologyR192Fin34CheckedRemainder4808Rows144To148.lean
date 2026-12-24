module

public import FiniteTopologyR192Fin34PureRemainder4808Rows144To148
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row144Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row144 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row144 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row144Mark00]; decide +kernel

theorem checked4808Row144Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row144 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row144 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row144Mark01]; decide +kernel

theorem checked4808Row144Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row144 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row144 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row144Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_144 : indexedFinalGate seed4808Row144 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row144) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row144Mark00, checked4808Row144Mark01, checked4808Row144Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_144

theorem checked4808Row145Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row145 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row145 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row145Mark00]; decide +kernel

theorem checked4808Row145Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row145 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row145 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row145Mark01]; decide +kernel

theorem checked4808Row145Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row145 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row145 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row145Mark02]; decide +kernel

theorem checked4808Row145Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row145 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row145 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row145Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_145 : indexedFinalGate seed4808Row145 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row145) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row145Mark00, checked4808Row145Mark01, checked4808Row145Mark02, checked4808Row145Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_145

theorem checked4808Row146Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row146 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row146 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row146Mark00]; decide +kernel

theorem checked4808Row146Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row146 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row146 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row146Mark01]; decide +kernel

theorem checked4808Row146Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row146 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row146 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row146Mark02]; decide +kernel

theorem checked4808Row146Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row146 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row146 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row146Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_146 : indexedFinalGate seed4808Row146 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row146) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row146Mark00, checked4808Row146Mark01, checked4808Row146Mark02, checked4808Row146Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_146

theorem checked4808Row147Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row147 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row147 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row147Mark00]; decide +kernel

theorem checked4808Row147Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row147 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row147 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row147Mark01]; decide +kernel

theorem checked4808Row147Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row147 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row147 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row147Mark02]; decide +kernel

theorem checked4808Row147Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row147 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row147 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row147Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_147 : indexedFinalGate seed4808Row147 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row147) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row147Mark00, checked4808Row147Mark01, checked4808Row147Mark02, checked4808Row147Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_147

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
