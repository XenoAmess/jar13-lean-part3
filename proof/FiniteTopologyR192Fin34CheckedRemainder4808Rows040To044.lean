module

public import FiniteTopologyR192Fin34PureRemainder4808Rows040To044
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row040Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row040 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row040 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row040Mark00]; decide +kernel

theorem checked4808Row040Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row040 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row040 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row040Mark01]; decide +kernel

theorem checked4808Row040Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row040 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row040 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row040Mark02]; decide +kernel

theorem checked4808Row040Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row040 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row040 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row040Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_040 : indexedFinalGate seed4808Row040 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row040) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row040Mark00, checked4808Row040Mark01, checked4808Row040Mark02, checked4808Row040Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_040

theorem checked4808Row041Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row041 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row041 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row041Mark00]; decide +kernel

theorem checked4808Row041Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row041 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row041 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row041Mark01]; decide +kernel

theorem checked4808Row041Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row041 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row041 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row041Mark02]; decide +kernel

theorem checked4808Row041Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row041 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row041 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row041Mark03]; decide +kernel

theorem checked4808Row041Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row041 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row041 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row041Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_041 : indexedFinalGate seed4808Row041 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row041) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row041Mark00, checked4808Row041Mark01, checked4808Row041Mark02, checked4808Row041Mark03, checked4808Row041Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_041

theorem checked4808Row042Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row042 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row042 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row042Mark00]; decide +kernel

theorem checked4808Row042Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row042 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row042 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row042Mark01]; decide +kernel

theorem checked4808Row042Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row042 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row042 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row042Mark02]; decide +kernel

theorem checked4808Row042Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row042 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row042 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row042Mark03]; decide +kernel

theorem checked4808Row042Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row042 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row042 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row042Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_042 : indexedFinalGate seed4808Row042 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row042) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row042Mark00, checked4808Row042Mark01, checked4808Row042Mark02, checked4808Row042Mark03, checked4808Row042Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_042

theorem checked4808Row043Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row043 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row043 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row043Mark00]; decide +kernel

theorem checked4808Row043Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row043 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row043 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row043Mark01]; decide +kernel

theorem checked4808Row043Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row043 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row043 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row043Mark02]; decide +kernel

theorem checked4808Row043Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row043 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row043 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row043Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_043 : indexedFinalGate seed4808Row043 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row043) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row043Mark00, checked4808Row043Mark01, checked4808Row043Mark02, checked4808Row043Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_043

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
