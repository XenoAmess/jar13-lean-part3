module

public import FiniteTopologyR192Fin34PureRemainder4808Rows064To068
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row064Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row064 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row064 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row064Mark00]; decide +kernel

theorem checked4808Row064Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row064 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row064 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row064Mark01]; decide +kernel

theorem checked4808Row064Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row064 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row064 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row064Mark02]; decide +kernel

theorem checked4808Row064Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row064 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row064 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row064Mark03]; decide +kernel

theorem checked4808Row064Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row064 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row064 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row064Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_064 : indexedFinalGate seed4808Row064 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row064) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row064Mark00, checked4808Row064Mark01, checked4808Row064Mark02, checked4808Row064Mark03, checked4808Row064Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_064

theorem checked4808Row065Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row065 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row065 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row065Mark00]; decide +kernel

theorem checked4808Row065Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row065 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row065 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row065Mark01]; decide +kernel

theorem checked4808Row065Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row065 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row065 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row065Mark02]; decide +kernel

theorem checked4808Row065Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row065 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row065 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row065Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_065 : indexedFinalGate seed4808Row065 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row065) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row065Mark00, checked4808Row065Mark01, checked4808Row065Mark02, checked4808Row065Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_065

theorem checked4808Row066Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row066 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row066 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row066Mark00]; decide +kernel

theorem checked4808Row066Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row066 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row066 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row066Mark01]; decide +kernel

theorem checked4808Row066Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row066 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row066 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row066Mark02]; decide +kernel

theorem checked4808Row066Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row066 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row066 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row066Mark03]; decide +kernel

theorem checked4808Row066Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row066 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row066 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row066Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_066 : indexedFinalGate seed4808Row066 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row066) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row066Mark00, checked4808Row066Mark01, checked4808Row066Mark02, checked4808Row066Mark03, checked4808Row066Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_066

theorem checked4808Row067Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row067 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row067 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row067Mark00]; decide +kernel

theorem checked4808Row067Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row067 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row067 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row067Mark01]; decide +kernel

theorem checked4808Row067Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row067 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row067 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row067Mark02]; decide +kernel

theorem checked4808Row067Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row067 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row067 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row067Mark03]; decide +kernel

theorem checked4808Row067Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row067 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row067 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row067Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_067 : indexedFinalGate seed4808Row067 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row067) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row067Mark00, checked4808Row067Mark01, checked4808Row067Mark02, checked4808Row067Mark03, checked4808Row067Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_067

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
