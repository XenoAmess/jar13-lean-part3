module

public import FiniteTopologyR192Fin34PureRemainder4808Rows136To140
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row136Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row136 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row136 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row136Mark00]; decide +kernel

theorem checked4808Row136Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row136 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row136 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row136Mark01]; decide +kernel

theorem checked4808Row136Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row136 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row136 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row136Mark02]; decide +kernel

theorem checked4808Row136Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row136 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row136 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row136Mark03]; decide +kernel

theorem checked4808Row136Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row136 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row136 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row136Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_136 : indexedFinalGate seed4808Row136 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row136) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row136Mark00, checked4808Row136Mark01, checked4808Row136Mark02, checked4808Row136Mark03, checked4808Row136Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_136

theorem checked4808Row137Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row137 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row137 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row137Mark00]; decide +kernel

theorem checked4808Row137Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row137 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row137 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row137Mark01]; decide +kernel

theorem checked4808Row137Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row137 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row137 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row137Mark02]; decide +kernel

theorem checked4808Row137Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row137 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row137 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row137Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_137 : indexedFinalGate seed4808Row137 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row137) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row137Mark00, checked4808Row137Mark01, checked4808Row137Mark02, checked4808Row137Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_137

theorem checked4808Row138Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row138 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row138 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row138Mark00]; decide +kernel

theorem checked4808Row138Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row138 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row138 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row138Mark01]; decide +kernel

theorem checked4808Row138Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row138 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row138 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row138Mark02]; decide +kernel

theorem checked4808Row138Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row138 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row138 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row138Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_138 : indexedFinalGate seed4808Row138 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row138) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row138Mark00, checked4808Row138Mark01, checked4808Row138Mark02, checked4808Row138Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_138

theorem checked4808Row139Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row139 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row139 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row139Mark00]; decide +kernel

theorem checked4808Row139Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row139 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row139 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row139Mark01]; decide +kernel

theorem checked4808Row139Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row139 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row139 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row139Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_139 : indexedFinalGate seed4808Row139 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row139) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row139Mark00, checked4808Row139Mark01, checked4808Row139Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_139

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
