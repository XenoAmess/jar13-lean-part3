module

public import FiniteTopologyR192Fin34PureRemainder4808Rows024To028
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row024Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row024 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row024 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row024Mark00]; decide +kernel

theorem checked4808Row024Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row024 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row024 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row024Mark01]; decide +kernel

theorem checked4808Row024Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row024 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row024 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row024Mark02]; decide +kernel

theorem checked4808Row024Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row024 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row024 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row024Mark03]; decide +kernel

theorem checked4808Row024Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row024 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row024 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row024Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_024 : indexedFinalGate seed4808Row024 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row024) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row024Mark00, checked4808Row024Mark01, checked4808Row024Mark02, checked4808Row024Mark03, checked4808Row024Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_024

theorem checked4808Row025Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row025 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row025 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row025Mark00]; decide +kernel

theorem checked4808Row025Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row025 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row025 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row025Mark01]; decide +kernel

theorem checked4808Row025Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row025 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row025 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row025Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_025 : indexedFinalGate seed4808Row025 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row025) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row025Mark00, checked4808Row025Mark01, checked4808Row025Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_025

theorem checked4808Row026Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row026 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row026 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row026Mark00]; decide +kernel

theorem checked4808Row026Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row026 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row026 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row026Mark01]; decide +kernel

theorem checked4808Row026Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row026 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row026 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row026Mark02]; decide +kernel

theorem checked4808Row026Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row026 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row026 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row026Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_026 : indexedFinalGate seed4808Row026 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row026) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row026Mark00, checked4808Row026Mark01, checked4808Row026Mark02, checked4808Row026Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_026

theorem checked4808Row027Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row027 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row027 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row027Mark00]; decide +kernel

theorem checked4808Row027Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row027 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row027 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row027Mark01]; decide +kernel

theorem checked4808Row027Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row027 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row027 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row027Mark02]; decide +kernel

theorem checked4808Row027Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row027 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row027 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row027Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_027 : indexedFinalGate seed4808Row027 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row027) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row027Mark00, checked4808Row027Mark01, checked4808Row027Mark02, checked4808Row027Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_027

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
