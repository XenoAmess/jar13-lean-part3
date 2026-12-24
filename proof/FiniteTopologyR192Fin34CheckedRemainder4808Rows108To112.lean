module

public import FiniteTopologyR192Fin34PureRemainder4808Rows108To112
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row108Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row108 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row108 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row108Mark00]; decide +kernel

theorem checked4808Row108Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row108 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row108 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row108Mark01]; decide +kernel

theorem checked4808Row108Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row108 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row108 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row108Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_108 : indexedFinalGate seed4808Row108 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row108) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row108Mark00, checked4808Row108Mark01, checked4808Row108Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_108

theorem checked4808Row109Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row109 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row109 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row109Mark00]; decide +kernel

theorem checked4808Row109Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row109 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row109 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row109Mark01]; decide +kernel

theorem checked4808Row109Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row109 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row109 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row109Mark02]; decide +kernel

theorem checked4808Row109Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row109 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row109 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row109Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_109 : indexedFinalGate seed4808Row109 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row109) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row109Mark00, checked4808Row109Mark01, checked4808Row109Mark02, checked4808Row109Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_109

theorem checked4808Row110Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row110 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row110 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row110Mark00]; decide +kernel

theorem checked4808Row110Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row110 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row110 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row110Mark01]; decide +kernel

theorem checked4808Row110Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row110 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row110 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row110Mark02]; decide +kernel

theorem checked4808Row110Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row110 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row110 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row110Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_110 : indexedFinalGate seed4808Row110 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row110) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row110Mark00, checked4808Row110Mark01, checked4808Row110Mark02, checked4808Row110Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_110

theorem checked4808Row111Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row111 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row111 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row111Mark00]; decide +kernel

theorem checked4808Row111Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row111 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row111 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row111Mark01]; decide +kernel

theorem checked4808Row111Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row111 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row111 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row111Mark02]; decide +kernel

theorem checked4808Row111Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row111 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row111 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row111Mark03]; decide +kernel

theorem checked4808Row111Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row111 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row111 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row111Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_111 : indexedFinalGate seed4808Row111 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row111) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row111Mark00, checked4808Row111Mark01, checked4808Row111Mark02, checked4808Row111Mark03, checked4808Row111Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_111

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
