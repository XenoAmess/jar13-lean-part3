module

public import FiniteTopologyR192Fin34PureRemainder4808Rows160To164
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row160Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row160 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row160 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row160Mark00]; decide +kernel

theorem checked4808Row160Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row160 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row160 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row160Mark01]; decide +kernel

theorem checked4808Row160Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row160 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row160 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row160Mark02]; decide +kernel

theorem checked4808Row160Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row160 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row160 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row160Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_160 : indexedFinalGate seed4808Row160 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row160) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row160Mark00, checked4808Row160Mark01, checked4808Row160Mark02, checked4808Row160Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_160

theorem checked4808Row161Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row161 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row161 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row161Mark00]; decide +kernel

theorem checked4808Row161Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row161 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row161 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row161Mark01]; decide +kernel

theorem checked4808Row161Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row161 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row161 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row161Mark02]; decide +kernel

theorem checked4808Row161Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row161 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row161 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row161Mark03]; decide +kernel

theorem checked4808Row161Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row161 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row161 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row161Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_161 : indexedFinalGate seed4808Row161 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row161) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row161Mark00, checked4808Row161Mark01, checked4808Row161Mark02, checked4808Row161Mark03, checked4808Row161Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_161

theorem checked4808Row162Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row162 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row162 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row162Mark00]; decide +kernel

theorem checked4808Row162Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row162 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row162 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row162Mark01]; decide +kernel

theorem checked4808Row162Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row162 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row162 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row162Mark02]; decide +kernel

theorem checked4808Row162Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row162 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row162 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row162Mark03]; decide +kernel

theorem checked4808Row162Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row162 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row162 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row162Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_162 : indexedFinalGate seed4808Row162 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row162) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row162Mark00, checked4808Row162Mark01, checked4808Row162Mark02, checked4808Row162Mark03, checked4808Row162Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_162

theorem checked4808Row163Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row163 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row163 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row163Mark00]; decide +kernel

theorem checked4808Row163Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row163 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row163 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row163Mark01]; decide +kernel

theorem checked4808Row163Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row163 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row163 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row163Mark02]; decide +kernel

theorem checked4808Row163Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row163 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row163 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row163Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_163 : indexedFinalGate seed4808Row163 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row163) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row163Mark00, checked4808Row163Mark01, checked4808Row163Mark02, checked4808Row163Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_163

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
