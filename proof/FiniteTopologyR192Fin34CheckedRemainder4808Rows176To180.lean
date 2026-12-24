module

public import FiniteTopologyR192Fin34PureRemainder4808Rows176To180
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row176Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row176 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row176 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row176Mark00]; decide +kernel

theorem checked4808Row176Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row176 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row176 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row176Mark01]; decide +kernel

theorem checked4808Row176Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row176 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row176 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row176Mark02]; decide +kernel

theorem checked4808Row176Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row176 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row176 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row176Mark03]; decide +kernel

theorem checked4808Row176Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row176 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row176 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row176Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_176 : indexedFinalGate seed4808Row176 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row176) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row176Mark00, checked4808Row176Mark01, checked4808Row176Mark02, checked4808Row176Mark03, checked4808Row176Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_176

theorem checked4808Row177Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row177 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row177 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row177Mark00]; decide +kernel

theorem checked4808Row177Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row177 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row177 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row177Mark01]; decide +kernel

theorem checked4808Row177Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row177 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row177 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row177Mark02]; decide +kernel

theorem checked4808Row177Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row177 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row177 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row177Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_177 : indexedFinalGate seed4808Row177 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row177) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row177Mark00, checked4808Row177Mark01, checked4808Row177Mark02, checked4808Row177Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_177

theorem checked4808Row178Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row178 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row178 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row178Mark00]; decide +kernel

theorem checked4808Row178Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row178 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row178 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row178Mark01]; decide +kernel

theorem checked4808Row178Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row178 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row178 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row178Mark02]; decide +kernel

theorem checked4808Row178Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row178 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row178 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row178Mark03]; decide +kernel

theorem checked4808Row178Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row178 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row178 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row178Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_178 : indexedFinalGate seed4808Row178 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row178) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row178Mark00, checked4808Row178Mark01, checked4808Row178Mark02, checked4808Row178Mark03, checked4808Row178Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_178

theorem checked4808Row179Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row179 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row179 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row179Mark00]; decide +kernel

theorem checked4808Row179Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row179 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row179 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row179Mark01]; decide +kernel

theorem checked4808Row179Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row179 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row179 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row179Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_179 : indexedFinalGate seed4808Row179 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row179) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row179Mark00, checked4808Row179Mark01, checked4808Row179Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_179

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
