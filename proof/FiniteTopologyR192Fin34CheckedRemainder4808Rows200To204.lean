module

public import FiniteTopologyR192Fin34PureRemainder4808Rows200To204
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row200Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row200 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row200 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row200Mark00]; decide +kernel

theorem checked4808Row200Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row200 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row200 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row200Mark01]; decide +kernel

theorem checked4808Row200Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row200 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row200 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row200Mark02]; decide +kernel

theorem checked4808Row200Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row200 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row200 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row200Mark03]; decide +kernel

theorem checked4808Row200Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row200 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row200 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row200Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_200 : indexedFinalGate seed4808Row200 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row200) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row200Mark00, checked4808Row200Mark01, checked4808Row200Mark02, checked4808Row200Mark03, checked4808Row200Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_200

theorem checked4808Row201Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row201 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row201 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row201Mark00]; decide +kernel

theorem checked4808Row201Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row201 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row201 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row201Mark01]; decide +kernel

theorem checked4808Row201Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row201 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row201 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row201Mark02]; decide +kernel

theorem checked4808Row201Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row201 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row201 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row201Mark03]; decide +kernel

theorem checked4808Row201Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row201 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row201 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row201Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_201 : indexedFinalGate seed4808Row201 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row201) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row201Mark00, checked4808Row201Mark01, checked4808Row201Mark02, checked4808Row201Mark03, checked4808Row201Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_201

theorem checked4808Row202Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row202 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row202 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row202Mark00]; decide +kernel

theorem checked4808Row202Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row202 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row202 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row202Mark01]; decide +kernel

theorem checked4808Row202Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row202 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row202 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row202Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_202 : indexedFinalGate seed4808Row202 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row202) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row202Mark00, checked4808Row202Mark01, checked4808Row202Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_202

theorem checked4808Row203Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row203 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row203 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row203Mark00]; decide +kernel

theorem checked4808Row203Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row203 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row203 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row203Mark01]; decide +kernel

theorem checked4808Row203Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row203 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row203 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row203Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_203 : indexedFinalGate seed4808Row203 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row203) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row203Mark00, checked4808Row203Mark01, checked4808Row203Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_203

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
