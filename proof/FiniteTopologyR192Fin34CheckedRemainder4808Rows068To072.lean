module

public import FiniteTopologyR192Fin34PureRemainder4808Rows068To072
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row068Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row068 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row068 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row068Mark00]; decide +kernel

theorem checked4808Row068Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row068 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row068 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row068Mark01]; decide +kernel

theorem checked4808Row068Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row068 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row068 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row068Mark02]; decide +kernel

theorem checked4808Row068Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row068 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row068 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row068Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_068 : indexedFinalGate seed4808Row068 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row068) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row068Mark00, checked4808Row068Mark01, checked4808Row068Mark02, checked4808Row068Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_068

theorem checked4808Row069Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row069 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row069 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row069Mark00]; decide +kernel

theorem checked4808Row069Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row069 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row069 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row069Mark01]; decide +kernel

theorem checked4808Row069Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row069 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row069 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row069Mark02]; decide +kernel

theorem checked4808Row069Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row069 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row069 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row069Mark03]; decide +kernel

theorem checked4808Row069Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row069 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row069 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row069Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_069 : indexedFinalGate seed4808Row069 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row069) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row069Mark00, checked4808Row069Mark01, checked4808Row069Mark02, checked4808Row069Mark03, checked4808Row069Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_069

theorem checked4808Row070Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row070 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row070 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row070Mark00]; decide +kernel

theorem checked4808Row070Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row070 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row070 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row070Mark01]; decide +kernel

theorem checked4808Row070Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row070 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row070 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row070Mark02]; decide +kernel

theorem checked4808Row070Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row070 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row070 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row070Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_070 : indexedFinalGate seed4808Row070 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row070) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row070Mark00, checked4808Row070Mark01, checked4808Row070Mark02, checked4808Row070Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_070

theorem checked4808Row071Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row071 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row071 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row071Mark00]; decide +kernel

theorem checked4808Row071Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row071 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row071 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row071Mark01]; decide +kernel

theorem checked4808Row071Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row071 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row071 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row071Mark02]; decide +kernel

theorem checked4808Row071Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row071 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row071 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row071Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_071 : indexedFinalGate seed4808Row071 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row071) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row071Mark00, checked4808Row071Mark01, checked4808Row071Mark02, checked4808Row071Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_071

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
