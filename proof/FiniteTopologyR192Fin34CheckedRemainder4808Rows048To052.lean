module

public import FiniteTopologyR192Fin34PureRemainder4808Rows048To052
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row048Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row048 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row048 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row048Mark00]; decide +kernel

theorem checked4808Row048Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row048 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row048 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row048Mark01]; decide +kernel

theorem checked4808Row048Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row048 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row048 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row048Mark02]; decide +kernel

theorem checked4808Row048Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row048 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row048 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row048Mark03]; decide +kernel

theorem checked4808Row048Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row048 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row048 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row048Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_048 : indexedFinalGate seed4808Row048 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row048) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row048Mark00, checked4808Row048Mark01, checked4808Row048Mark02, checked4808Row048Mark03, checked4808Row048Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_048

theorem checked4808Row049Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row049 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row049 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row049Mark00]; decide +kernel

theorem checked4808Row049Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row049 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row049 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row049Mark01]; decide +kernel

theorem checked4808Row049Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row049 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row049 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row049Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_049 : indexedFinalGate seed4808Row049 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row049) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row049Mark00, checked4808Row049Mark01, checked4808Row049Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_049

theorem checked4808Row050Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row050 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row050 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row050Mark00]; decide +kernel

theorem checked4808Row050Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row050 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row050 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row050Mark01]; decide +kernel

theorem checked4808Row050Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row050 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row050 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row050Mark02]; decide +kernel

theorem checked4808Row050Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row050 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row050 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row050Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_050 : indexedFinalGate seed4808Row050 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row050) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row050Mark00, checked4808Row050Mark01, checked4808Row050Mark02, checked4808Row050Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_050

theorem checked4808Row051Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row051 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row051 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row051Mark00]; decide +kernel

theorem checked4808Row051Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row051 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row051 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row051Mark01]; decide +kernel

theorem checked4808Row051Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row051 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row051 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row051Mark02]; decide +kernel

theorem checked4808Row051Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row051 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row051 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row051Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_051 : indexedFinalGate seed4808Row051 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row051) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row051Mark00, checked4808Row051Mark01, checked4808Row051Mark02, checked4808Row051Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_051

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
