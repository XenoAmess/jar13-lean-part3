module

public import FiniteTopologyR192Fin34PureRemainder4808Rows132To136
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row132Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row132 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row132 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row132Mark00]; decide +kernel

theorem checked4808Row132Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row132 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row132 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row132Mark01]; decide +kernel

theorem checked4808Row132Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row132 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row132 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row132Mark02]; decide +kernel

theorem checked4808Row132Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row132 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row132 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row132Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_132 : indexedFinalGate seed4808Row132 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row132) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row132Mark00, checked4808Row132Mark01, checked4808Row132Mark02, checked4808Row132Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_132

theorem checked4808Row133Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row133 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row133 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row133Mark00]; decide +kernel

theorem checked4808Row133Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row133 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row133 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row133Mark01]; decide +kernel

theorem checked4808Row133Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row133 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row133 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row133Mark02]; decide +kernel

theorem checked4808Row133Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row133 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row133 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row133Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_133 : indexedFinalGate seed4808Row133 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row133) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row133Mark00, checked4808Row133Mark01, checked4808Row133Mark02, checked4808Row133Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_133

theorem checked4808Row134Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row134 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row134 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row134Mark00]; decide +kernel

theorem checked4808Row134Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row134 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row134 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row134Mark01]; decide +kernel

theorem checked4808Row134Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row134 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row134 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row134Mark02]; decide +kernel

theorem checked4808Row134Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row134 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row134 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row134Mark03]; decide +kernel

theorem checked4808Row134Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row134 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row134 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row134Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_134 : indexedFinalGate seed4808Row134 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row134) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row134Mark00, checked4808Row134Mark01, checked4808Row134Mark02, checked4808Row134Mark03, checked4808Row134Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_134

theorem checked4808Row135Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row135 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row135 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row135Mark00]; decide +kernel

theorem checked4808Row135Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row135 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row135 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row135Mark01]; decide +kernel

theorem checked4808Row135Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row135 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row135 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row135Mark02]; decide +kernel

theorem checked4808Row135Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row135 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row135 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row135Mark03]; decide +kernel

theorem checked4808Row135Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row135 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row135 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row135Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_135 : indexedFinalGate seed4808Row135 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row135) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row135Mark00, checked4808Row135Mark01, checked4808Row135Mark02, checked4808Row135Mark03, checked4808Row135Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_135

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
