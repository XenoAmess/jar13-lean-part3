module

public import FiniteTopologyR192Fin34PureRemainder4808Rows196To200
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row196Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row196 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row196 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row196Mark00]; decide +kernel

theorem checked4808Row196Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row196 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row196 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row196Mark01]; decide +kernel

theorem checked4808Row196Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row196 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row196 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row196Mark02]; decide +kernel

theorem checked4808Row196Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row196 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row196 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row196Mark03]; decide +kernel

theorem checked4808Row196Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row196 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row196 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row196Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_196 : indexedFinalGate seed4808Row196 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row196) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row196Mark00, checked4808Row196Mark01, checked4808Row196Mark02, checked4808Row196Mark03, checked4808Row196Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_196

theorem checked4808Row197Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row197 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row197 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row197Mark00]; decide +kernel

theorem checked4808Row197Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row197 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row197 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row197Mark01]; decide +kernel

theorem checked4808Row197Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row197 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row197 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row197Mark02]; decide +kernel

theorem checked4808Row197Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row197 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row197 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row197Mark03]; decide +kernel

theorem checked4808Row197Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row197 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row197 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row197Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_197 : indexedFinalGate seed4808Row197 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row197) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row197Mark00, checked4808Row197Mark01, checked4808Row197Mark02, checked4808Row197Mark03, checked4808Row197Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_197

theorem checked4808Row198Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row198 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row198 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row198Mark00]; decide +kernel

theorem checked4808Row198Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row198 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row198 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row198Mark01]; decide +kernel

theorem checked4808Row198Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row198 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row198 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row198Mark02]; decide +kernel

theorem checked4808Row198Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row198 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row198 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row198Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_198 : indexedFinalGate seed4808Row198 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row198) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row198Mark00, checked4808Row198Mark01, checked4808Row198Mark02, checked4808Row198Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_198

theorem checked4808Row199Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row199 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row199 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row199Mark00]; decide +kernel

theorem checked4808Row199Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row199 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row199 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row199Mark01]; decide +kernel

theorem checked4808Row199Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row199 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row199 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row199Mark02]; decide +kernel

theorem checked4808Row199Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row199 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row199 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row199Mark03]; decide +kernel

theorem checked4808Row199Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row199 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row199 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row199Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_199 : indexedFinalGate seed4808Row199 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row199) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row199Mark00, checked4808Row199Mark01, checked4808Row199Mark02, checked4808Row199Mark03, checked4808Row199Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_199

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
