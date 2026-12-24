module

public import FiniteTopologyR192Fin34PureRemainder4808Rows104To108
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row104Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row104 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row104 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row104Mark00]; decide +kernel

theorem checked4808Row104Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row104 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row104 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row104Mark01]; decide +kernel

theorem checked4808Row104Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row104 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row104 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row104Mark02]; decide +kernel

theorem checked4808Row104Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row104 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row104 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row104Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_104 : indexedFinalGate seed4808Row104 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row104) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row104Mark00, checked4808Row104Mark01, checked4808Row104Mark02, checked4808Row104Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_104

theorem checked4808Row105Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row105 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row105 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row105Mark00]; decide +kernel

theorem checked4808Row105Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row105 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row105 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row105Mark01]; decide +kernel

theorem checked4808Row105Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row105 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row105 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row105Mark02]; decide +kernel

theorem checked4808Row105Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row105 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row105 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row105Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_105 : indexedFinalGate seed4808Row105 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row105) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row105Mark00, checked4808Row105Mark01, checked4808Row105Mark02, checked4808Row105Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_105

theorem checked4808Row106Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row106 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row106 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row106Mark00]; decide +kernel

theorem checked4808Row106Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row106 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row106 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row106Mark01]; decide +kernel

theorem checked4808Row106Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row106 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row106 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row106Mark02]; decide +kernel

theorem checked4808Row106Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row106 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row106 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row106Mark03]; decide +kernel

theorem checked4808Row106Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row106 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row106 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row106Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_106 : indexedFinalGate seed4808Row106 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row106) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row106Mark00, checked4808Row106Mark01, checked4808Row106Mark02, checked4808Row106Mark03, checked4808Row106Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_106

theorem checked4808Row107Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row107 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row107 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row107Mark00]; decide +kernel

theorem checked4808Row107Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row107 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row107 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row107Mark01]; decide +kernel

theorem checked4808Row107Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row107 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row107 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row107Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_107 : indexedFinalGate seed4808Row107 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row107) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row107Mark00, checked4808Row107Mark01, checked4808Row107Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_107

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
