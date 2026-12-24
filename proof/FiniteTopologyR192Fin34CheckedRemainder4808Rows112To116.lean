module

public import FiniteTopologyR192Fin34PureRemainder4808Rows112To116
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row112Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row112 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row112 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row112Mark00]; decide +kernel

theorem checked4808Row112Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row112 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row112 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row112Mark01]; decide +kernel

theorem checked4808Row112Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row112 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row112 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row112Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_112 : indexedFinalGate seed4808Row112 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row112) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row112Mark00, checked4808Row112Mark01, checked4808Row112Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_112

theorem checked4808Row113Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row113 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row113 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row113Mark00]; decide +kernel

theorem checked4808Row113Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row113 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row113 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row113Mark01]; decide +kernel

theorem checked4808Row113Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row113 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row113 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row113Mark02]; decide +kernel

theorem checked4808Row113Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row113 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row113 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row113Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_113 : indexedFinalGate seed4808Row113 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row113) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row113Mark00, checked4808Row113Mark01, checked4808Row113Mark02, checked4808Row113Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_113

theorem checked4808Row114Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row114 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row114 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row114Mark00]; decide +kernel

theorem checked4808Row114Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row114 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row114 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row114Mark01]; decide +kernel

theorem checked4808Row114Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row114 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row114 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row114Mark02]; decide +kernel

theorem checked4808Row114Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row114 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row114 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row114Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_114 : indexedFinalGate seed4808Row114 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row114) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row114Mark00, checked4808Row114Mark01, checked4808Row114Mark02, checked4808Row114Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_114

theorem checked4808Row115Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row115 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row115 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row115Mark00]; decide +kernel

theorem checked4808Row115Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row115 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row115 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row115Mark01]; decide +kernel

theorem checked4808Row115Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row115 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row115 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row115Mark02]; decide +kernel

theorem checked4808Row115Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row115 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row115 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row115Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_115 : indexedFinalGate seed4808Row115 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row115) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row115Mark00, checked4808Row115Mark01, checked4808Row115Mark02, checked4808Row115Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_115

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
