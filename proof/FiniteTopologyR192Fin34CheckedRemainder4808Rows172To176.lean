module

public import FiniteTopologyR192Fin34PureRemainder4808Rows172To176
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row172Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row172 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row172 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row172Mark00]; decide +kernel

theorem checked4808Row172Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row172 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row172 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row172Mark01]; decide +kernel

theorem checked4808Row172Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row172 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row172 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row172Mark02]; decide +kernel

theorem checked4808Row172Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row172 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row172 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row172Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_172 : indexedFinalGate seed4808Row172 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row172) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row172Mark00, checked4808Row172Mark01, checked4808Row172Mark02, checked4808Row172Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_172

theorem checked4808Row173Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row173 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row173 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row173Mark00]; decide +kernel

theorem checked4808Row173Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row173 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row173 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row173Mark01]; decide +kernel

theorem checked4808Row173Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row173 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row173 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row173Mark02]; decide +kernel

theorem checked4808Row173Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row173 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row173 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row173Mark03]; decide +kernel

theorem checked4808Row173Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row173 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row173 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row173Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_173 : indexedFinalGate seed4808Row173 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row173) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row173Mark00, checked4808Row173Mark01, checked4808Row173Mark02, checked4808Row173Mark03, checked4808Row173Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_173

theorem checked4808Row174Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row174 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row174 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row174Mark00]; decide +kernel

theorem checked4808Row174Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row174 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row174 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row174Mark01]; decide +kernel

theorem checked4808Row174Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row174 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row174 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row174Mark02]; decide +kernel

theorem checked4808Row174Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row174 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row174 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row174Mark03]; decide +kernel

theorem checked4808Row174Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row174 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row174 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row174Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_174 : indexedFinalGate seed4808Row174 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row174) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row174Mark00, checked4808Row174Mark01, checked4808Row174Mark02, checked4808Row174Mark03, checked4808Row174Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_174

theorem checked4808Row175Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row175 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row175 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row175Mark00]; decide +kernel

theorem checked4808Row175Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row175 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row175 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row175Mark01]; decide +kernel

theorem checked4808Row175Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row175 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row175 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row175Mark02]; decide +kernel

theorem checked4808Row175Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row175 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row175 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row175Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_175 : indexedFinalGate seed4808Row175 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row175) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row175Mark00, checked4808Row175Mark01, checked4808Row175Mark02, checked4808Row175Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_175

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
