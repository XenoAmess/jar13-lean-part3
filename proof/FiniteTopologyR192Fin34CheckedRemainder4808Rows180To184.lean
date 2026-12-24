module

public import FiniteTopologyR192Fin34PureRemainder4808Rows180To184
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row180Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row180 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row180 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row180Mark00]; decide +kernel

theorem checked4808Row180Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row180 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row180 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row180Mark01]; decide +kernel

theorem checked4808Row180Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row180 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row180 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row180Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_180 : indexedFinalGate seed4808Row180 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row180) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row180Mark00, checked4808Row180Mark01, checked4808Row180Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_180

theorem checked4808Row181Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row181 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row181 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row181Mark00]; decide +kernel

theorem checked4808Row181Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row181 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row181 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row181Mark01]; decide +kernel

theorem checked4808Row181Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row181 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row181 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row181Mark02]; decide +kernel

theorem checked4808Row181Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row181 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row181 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row181Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_181 : indexedFinalGate seed4808Row181 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row181) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row181Mark00, checked4808Row181Mark01, checked4808Row181Mark02, checked4808Row181Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_181

theorem checked4808Row182Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row182 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row182 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row182Mark00]; decide +kernel

theorem checked4808Row182Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row182 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row182 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row182Mark01]; decide +kernel

theorem checked4808Row182Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row182 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row182 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row182Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_182 : indexedFinalGate seed4808Row182 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row182) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row182Mark00, checked4808Row182Mark01, checked4808Row182Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_182

theorem checked4808Row183Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row183 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row183 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row183Mark00]; decide +kernel

theorem checked4808Row183Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row183 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row183 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row183Mark01]; decide +kernel

theorem checked4808Row183Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row183 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row183 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row183Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_183 : indexedFinalGate seed4808Row183 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row183) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row183Mark00, checked4808Row183Mark01, checked4808Row183Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_183

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
