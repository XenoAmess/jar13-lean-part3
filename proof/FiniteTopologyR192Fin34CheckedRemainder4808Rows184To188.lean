module

public import FiniteTopologyR192Fin34PureRemainder4808Rows184To188
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row184Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row184 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row184 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row184Mark00]; decide +kernel

theorem checked4808Row184Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row184 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row184 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row184Mark01]; decide +kernel

theorem checked4808Row184Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row184 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row184 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row184Mark02]; decide +kernel

theorem checked4808Row184Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row184 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row184 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row184Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_184 : indexedFinalGate seed4808Row184 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row184) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row184Mark00, checked4808Row184Mark01, checked4808Row184Mark02, checked4808Row184Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_184

theorem checked4808Row185Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row185 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row185 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row185Mark00]; decide +kernel

theorem checked4808Row185Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row185 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row185 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row185Mark01]; decide +kernel

theorem checked4808Row185Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row185 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row185 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row185Mark02]; decide +kernel

theorem checked4808Row185Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row185 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row185 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row185Mark03]; decide +kernel

theorem checked4808Row185Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row185 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row185 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row185Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_185 : indexedFinalGate seed4808Row185 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row185) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row185Mark00, checked4808Row185Mark01, checked4808Row185Mark02, checked4808Row185Mark03, checked4808Row185Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_185

theorem checked4808Row186Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row186 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row186 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row186Mark00]; decide +kernel

theorem checked4808Row186Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row186 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row186 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row186Mark01]; decide +kernel

theorem checked4808Row186Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row186 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row186 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row186Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_186 : indexedFinalGate seed4808Row186 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row186) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row186Mark00, checked4808Row186Mark01, checked4808Row186Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_186

theorem checked4808Row187Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row187 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row187 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row187Mark00]; decide +kernel

theorem checked4808Row187Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row187 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row187 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row187Mark01]; decide +kernel

theorem checked4808Row187Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row187 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row187 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row187Mark02]; decide +kernel

theorem checked4808Row187Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row187 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row187 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row187Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_187 : indexedFinalGate seed4808Row187 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row187) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row187Mark00, checked4808Row187Mark01, checked4808Row187Mark02, checked4808Row187Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_187

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
