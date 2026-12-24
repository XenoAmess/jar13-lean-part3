module

public import FiniteTopologyR192Fin34PureRemainder4808Rows044To048
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row044Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row044 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row044 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row044Mark00]; decide +kernel

theorem checked4808Row044Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row044 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row044 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row044Mark01]; decide +kernel

theorem checked4808Row044Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row044 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row044 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row044Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_044 : indexedFinalGate seed4808Row044 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row044) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row044Mark00, checked4808Row044Mark01, checked4808Row044Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_044

theorem checked4808Row045Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row045 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row045 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row045Mark00]; decide +kernel

theorem checked4808Row045Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row045 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row045 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row045Mark01]; decide +kernel

theorem checked4808Row045Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row045 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row045 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row045Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_045 : indexedFinalGate seed4808Row045 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row045) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row045Mark00, checked4808Row045Mark01, checked4808Row045Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_045

theorem checked4808Row046Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row046 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row046 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row046Mark00]; decide +kernel

theorem checked4808Row046Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row046 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row046 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row046Mark01]; decide +kernel

theorem checked4808Row046Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row046 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row046 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row046Mark02]; decide +kernel

theorem checked4808Row046Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row046 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row046 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row046Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_046 : indexedFinalGate seed4808Row046 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row046) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row046Mark00, checked4808Row046Mark01, checked4808Row046Mark02, checked4808Row046Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_046

theorem checked4808Row047Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row047 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row047 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row047Mark00]; decide +kernel

theorem checked4808Row047Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row047 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row047 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row047Mark01]; decide +kernel

theorem checked4808Row047Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row047 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row047 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row047Mark02]; decide +kernel

theorem checked4808Row047Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row047 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row047 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row047Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_047 : indexedFinalGate seed4808Row047 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row047) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row047Mark00, checked4808Row047Mark01, checked4808Row047Mark02, checked4808Row047Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_047

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
