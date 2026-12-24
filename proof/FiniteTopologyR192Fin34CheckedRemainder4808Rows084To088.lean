module

public import FiniteTopologyR192Fin34PureRemainder4808Rows084To088
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row084Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row084 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row084 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row084Mark00]; decide +kernel

theorem checked4808Row084Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row084 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row084 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row084Mark01]; decide +kernel

theorem checked4808Row084Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row084 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row084 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row084Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_084 : indexedFinalGate seed4808Row084 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row084) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row084Mark00, checked4808Row084Mark01, checked4808Row084Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_084

theorem checked4808Row085Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row085 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row085 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row085Mark00]; decide +kernel

theorem checked4808Row085Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row085 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row085 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row085Mark01]; decide +kernel

theorem checked4808Row085Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row085 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row085 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row085Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_085 : indexedFinalGate seed4808Row085 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row085) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row085Mark00, checked4808Row085Mark01, checked4808Row085Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_085

theorem checked4808Row086Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row086 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row086 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row086Mark00]; decide +kernel

theorem checked4808Row086Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row086 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row086 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row086Mark01]; decide +kernel

theorem checked4808Row086Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row086 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row086 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row086Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_086 : indexedFinalGate seed4808Row086 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row086) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row086Mark00, checked4808Row086Mark01, checked4808Row086Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_086

theorem checked4808Row087Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row087 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row087 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row087Mark00]; decide +kernel

theorem checked4808Row087Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row087 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row087 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row087Mark01]; decide +kernel

theorem checked4808Row087Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row087 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row087 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row087Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_087 : indexedFinalGate seed4808Row087 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row087) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row087Mark00, checked4808Row087Mark01, checked4808Row087Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_087

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
