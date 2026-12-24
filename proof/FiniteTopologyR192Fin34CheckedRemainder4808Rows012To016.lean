module

public import FiniteTopologyR192Fin34PureRemainder4808Rows012To016
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row012Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row012 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row012 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row012Mark00]; decide +kernel

theorem checked4808Row012Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row012 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row012 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row012Mark01]; decide +kernel

theorem checked4808Row012Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row012 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row012 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row012Mark02]; decide +kernel

theorem checked4808Row012Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row012 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row012 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row012Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_012 : indexedFinalGate seed4808Row012 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row012) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row012Mark00, checked4808Row012Mark01, checked4808Row012Mark02, checked4808Row012Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_012

theorem checked4808Row013Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row013 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row013 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row013Mark00]; decide +kernel

theorem checked4808Row013Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row013 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row013 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row013Mark01]; decide +kernel

theorem checked4808Row013Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row013 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row013 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row013Mark02]; decide +kernel

theorem checked4808Row013Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row013 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row013 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row013Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_013 : indexedFinalGate seed4808Row013 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row013) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row013Mark00, checked4808Row013Mark01, checked4808Row013Mark02, checked4808Row013Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_013

theorem checked4808Row014Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row014 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row014 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row014Mark00]; decide +kernel

theorem checked4808Row014Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row014 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row014 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row014Mark01]; decide +kernel

theorem checked4808Row014Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row014 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row014 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row014Mark02]; decide +kernel

theorem checked4808Row014Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row014 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row014 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row014Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_014 : indexedFinalGate seed4808Row014 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row014) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row014Mark00, checked4808Row014Mark01, checked4808Row014Mark02, checked4808Row014Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_014

theorem checked4808Row015Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row015 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row015 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row015Mark00]; decide +kernel

theorem checked4808Row015Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row015 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row015 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row015Mark01]; decide +kernel

theorem checked4808Row015Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row015 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row015 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row015Mark02]; decide +kernel

theorem checked4808Row015Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row015 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row015 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row015Mark03]; decide +kernel

theorem checked4808Row015Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row015 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row015 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row015Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_015 : indexedFinalGate seed4808Row015 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row015) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row015Mark00, checked4808Row015Mark01, checked4808Row015Mark02, checked4808Row015Mark03, checked4808Row015Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_015

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
