module

public import FiniteTopologyR192Fin34PureRemainder4808Rows148To152
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row148Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row148 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row148 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row148Mark00]; decide +kernel

theorem checked4808Row148Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row148 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row148 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row148Mark01]; decide +kernel

theorem checked4808Row148Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row148 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row148 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row148Mark02]; decide +kernel

theorem checked4808Row148Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row148 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row148 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row148Mark03]; decide +kernel

theorem checked4808Row148Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row148 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row148 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row148Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_148 : indexedFinalGate seed4808Row148 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row148) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row148Mark00, checked4808Row148Mark01, checked4808Row148Mark02, checked4808Row148Mark03, checked4808Row148Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_148

theorem checked4808Row149Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row149 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row149 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row149Mark00]; decide +kernel

theorem checked4808Row149Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row149 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row149 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row149Mark01]; decide +kernel

theorem checked4808Row149Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row149 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row149 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row149Mark02]; decide +kernel

theorem checked4808Row149Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row149 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row149 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row149Mark03]; decide +kernel

theorem checked4808Row149Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row149 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row149 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row149Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_149 : indexedFinalGate seed4808Row149 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row149) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row149Mark00, checked4808Row149Mark01, checked4808Row149Mark02, checked4808Row149Mark03, checked4808Row149Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_149

theorem checked4808Row150Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row150 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row150 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row150Mark00]; decide +kernel

theorem checked4808Row150Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row150 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row150 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row150Mark01]; decide +kernel

theorem checked4808Row150Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row150 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row150 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row150Mark02]; decide +kernel

theorem checked4808Row150Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row150 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row150 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row150Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_150 : indexedFinalGate seed4808Row150 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row150) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row150Mark00, checked4808Row150Mark01, checked4808Row150Mark02, checked4808Row150Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_150

theorem checked4808Row151Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row151 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row151 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row151Mark00]; decide +kernel

theorem checked4808Row151Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row151 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row151 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row151Mark01]; decide +kernel

theorem checked4808Row151Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row151 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row151 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row151Mark02]; decide +kernel

theorem checked4808Row151Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row151 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row151 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row151Mark03]; decide +kernel

theorem checked4808Row151Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row151 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row151 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row151Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_151 : indexedFinalGate seed4808Row151 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row151) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row151Mark00, checked4808Row151Mark01, checked4808Row151Mark02, checked4808Row151Mark03, checked4808Row151Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_151

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
