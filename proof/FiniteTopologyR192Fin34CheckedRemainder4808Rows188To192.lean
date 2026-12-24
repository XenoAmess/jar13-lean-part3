module

public import FiniteTopologyR192Fin34PureRemainder4808Rows188To192
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row188Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row188 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row188 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row188Mark00]; decide +kernel

theorem checked4808Row188Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row188 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row188 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row188Mark01]; decide +kernel

theorem checked4808Row188Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row188 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row188 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row188Mark02]; decide +kernel

theorem checked4808Row188Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row188 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row188 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row188Mark03]; decide +kernel

theorem checked4808Row188Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row188 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row188 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row188Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_188 : indexedFinalGate seed4808Row188 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row188) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row188Mark00, checked4808Row188Mark01, checked4808Row188Mark02, checked4808Row188Mark03, checked4808Row188Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_188

theorem checked4808Row189Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row189 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row189 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row189Mark00]; decide +kernel

theorem checked4808Row189Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row189 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row189 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row189Mark01]; decide +kernel

theorem checked4808Row189Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row189 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row189 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row189Mark02]; decide +kernel

theorem checked4808Row189Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row189 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row189 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row189Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_189 : indexedFinalGate seed4808Row189 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row189) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row189Mark00, checked4808Row189Mark01, checked4808Row189Mark02, checked4808Row189Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_189

theorem checked4808Row190Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row190 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row190 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row190Mark00]; decide +kernel

theorem checked4808Row190Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row190 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row190 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row190Mark01]; decide +kernel

theorem checked4808Row190Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row190 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row190 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row190Mark02]; decide +kernel

theorem checked4808Row190Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row190 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row190 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row190Mark03]; decide +kernel

theorem checked4808Row190Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row190 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row190 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row190Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_190 : indexedFinalGate seed4808Row190 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row190) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row190Mark00, checked4808Row190Mark01, checked4808Row190Mark02, checked4808Row190Mark03, checked4808Row190Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_190

theorem checked4808Row191Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row191 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row191 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row191Mark00]; decide +kernel

theorem checked4808Row191Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row191 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row191 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row191Mark01]; decide +kernel

theorem checked4808Row191Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row191 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row191 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row191Mark02]; decide +kernel

theorem checked4808Row191Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row191 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row191 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row191Mark03]; decide +kernel

theorem checked4808Row191Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row191 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row191 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row191Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_191 : indexedFinalGate seed4808Row191 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row191) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row191Mark00, checked4808Row191Mark01, checked4808Row191Mark02, checked4808Row191Mark03, checked4808Row191Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_191

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
