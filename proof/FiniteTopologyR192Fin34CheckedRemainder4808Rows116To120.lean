module

public import FiniteTopologyR192Fin34PureRemainder4808Rows116To120
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row116Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row116 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row116 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row116Mark00]; decide +kernel

theorem checked4808Row116Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row116 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row116 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row116Mark01]; decide +kernel

theorem checked4808Row116Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row116 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row116 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row116Mark02]; decide +kernel

theorem checked4808Row116Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row116 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row116 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row116Mark03]; decide +kernel

theorem checked4808Row116Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row116 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row116 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row116Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_116 : indexedFinalGate seed4808Row116 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row116) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row116Mark00, checked4808Row116Mark01, checked4808Row116Mark02, checked4808Row116Mark03, checked4808Row116Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_116

theorem checked4808Row117Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row117 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row117 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row117Mark00]; decide +kernel

theorem checked4808Row117Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row117 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row117 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row117Mark01]; decide +kernel

theorem checked4808Row117Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row117 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row117 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row117Mark02]; decide +kernel

theorem checked4808Row117Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row117 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row117 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row117Mark03]; decide +kernel

theorem checked4808Row117Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row117 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row117 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row117Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_117 : indexedFinalGate seed4808Row117 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row117) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row117Mark00, checked4808Row117Mark01, checked4808Row117Mark02, checked4808Row117Mark03, checked4808Row117Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_117

theorem checked4808Row118Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row118 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row118 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row118Mark00]; decide +kernel

theorem checked4808Row118Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row118 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row118 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row118Mark01]; decide +kernel

theorem checked4808Row118Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row118 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row118 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row118Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_118 : indexedFinalGate seed4808Row118 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row118) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row118Mark00, checked4808Row118Mark01, checked4808Row118Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_118

theorem checked4808Row119Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row119 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row119 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row119Mark00]; decide +kernel

theorem checked4808Row119Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row119 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row119 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row119Mark01]; decide +kernel

theorem checked4808Row119Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row119 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row119 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row119Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_119 : indexedFinalGate seed4808Row119 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row119) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row119Mark00, checked4808Row119Mark01, checked4808Row119Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_119

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
