module

public import FiniteTopologyR192Fin34PureRemainder4808Rows080To084
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row080Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row080 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row080 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row080Mark00]; decide +kernel

theorem checked4808Row080Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row080 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row080 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row080Mark01]; decide +kernel

theorem checked4808Row080Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row080 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row080 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row080Mark02]; decide +kernel

theorem checked4808Row080Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row080 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row080 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row080Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_080 : indexedFinalGate seed4808Row080 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row080) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row080Mark00, checked4808Row080Mark01, checked4808Row080Mark02, checked4808Row080Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_080

theorem checked4808Row081Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row081 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row081 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row081Mark00]; decide +kernel

theorem checked4808Row081Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row081 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row081 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row081Mark01]; decide +kernel

theorem checked4808Row081Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row081 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row081 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row081Mark02]; decide +kernel

theorem checked4808Row081Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row081 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row081 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row081Mark03]; decide +kernel

theorem checked4808Row081Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row081 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row081 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row081Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_081 : indexedFinalGate seed4808Row081 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row081) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row081Mark00, checked4808Row081Mark01, checked4808Row081Mark02, checked4808Row081Mark03, checked4808Row081Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_081

theorem checked4808Row082Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row082 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row082 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row082Mark00]; decide +kernel

theorem checked4808Row082Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row082 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row082 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row082Mark01]; decide +kernel

theorem checked4808Row082Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row082 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row082 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row082Mark02]; decide +kernel

theorem checked4808Row082Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row082 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row082 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row082Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_082 : indexedFinalGate seed4808Row082 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row082) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row082Mark00, checked4808Row082Mark01, checked4808Row082Mark02, checked4808Row082Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_082

theorem checked4808Row083Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row083 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row083 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row083Mark00]; decide +kernel

theorem checked4808Row083Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row083 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row083 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row083Mark01]; decide +kernel

theorem checked4808Row083Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row083 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row083 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row083Mark02]; decide +kernel

theorem checked4808Row083Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row083 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row083 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row083Mark03]; decide +kernel

theorem checked4808Row083Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row083 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row083 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row083Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_083 : indexedFinalGate seed4808Row083 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row083) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row083Mark00, checked4808Row083Mark01, checked4808Row083Mark02, checked4808Row083Mark03, checked4808Row083Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_083

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
