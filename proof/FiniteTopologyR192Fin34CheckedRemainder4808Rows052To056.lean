module

public import FiniteTopologyR192Fin34PureRemainder4808Rows052To056
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row052Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row052 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row052 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row052Mark00]; decide +kernel

theorem checked4808Row052Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row052 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row052 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row052Mark01]; decide +kernel

theorem checked4808Row052Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row052 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row052 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row052Mark02]; decide +kernel

theorem checked4808Row052Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row052 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row052 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row052Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_052 : indexedFinalGate seed4808Row052 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row052) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row052Mark00, checked4808Row052Mark01, checked4808Row052Mark02, checked4808Row052Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_052

theorem checked4808Row053Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row053 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row053 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row053Mark00]; decide +kernel

theorem checked4808Row053Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row053 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row053 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row053Mark01]; decide +kernel

theorem checked4808Row053Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row053 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row053 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row053Mark02]; decide +kernel

theorem checked4808Row053Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row053 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row053 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row053Mark03]; decide +kernel

theorem checked4808Row053Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row053 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row053 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row053Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_053 : indexedFinalGate seed4808Row053 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row053) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row053Mark00, checked4808Row053Mark01, checked4808Row053Mark02, checked4808Row053Mark03, checked4808Row053Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_053

theorem checked4808Row054Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row054 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row054 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row054Mark00]; decide +kernel

theorem checked4808Row054Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row054 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row054 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row054Mark01]; decide +kernel

theorem checked4808Row054Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row054 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row054 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row054Mark02]; decide +kernel

theorem checked4808Row054Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row054 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row054 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row054Mark03]; decide +kernel

theorem checked4808Row054Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row054 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row054 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row054Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_054 : indexedFinalGate seed4808Row054 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row054) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row054Mark00, checked4808Row054Mark01, checked4808Row054Mark02, checked4808Row054Mark03, checked4808Row054Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_054

theorem checked4808Row055Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row055 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row055 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row055Mark00]; decide +kernel

theorem checked4808Row055Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row055 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row055 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row055Mark01]; decide +kernel

theorem checked4808Row055Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row055 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row055 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row055Mark02]; decide +kernel

theorem checked4808Row055Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row055 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row055 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row055Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_055 : indexedFinalGate seed4808Row055 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row055) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row055Mark00, checked4808Row055Mark01, checked4808Row055Mark02, checked4808Row055Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_055

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
