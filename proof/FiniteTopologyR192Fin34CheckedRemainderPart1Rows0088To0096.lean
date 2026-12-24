module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0088To0096
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0088Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0088 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0088 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0088Mark00]; decide +kernel

theorem checkedPart1Row0088Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0088 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0088 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0088Mark01]; decide +kernel

theorem checkedPart1Row0088Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0088 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0088 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0088Mark02]; decide +kernel

theorem checkedPart1Row0088Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0088 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0088 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0088Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0088 : indexedFinalGate seedPart1Row0088 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0088) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0088Mark00, checkedPart1Row0088Mark01, checkedPart1Row0088Mark02, checkedPart1Row0088Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0088

theorem checkedPart1Row0089Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0089 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0089 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0089Mark00]; decide +kernel

theorem checkedPart1Row0089Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0089 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0089 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0089Mark01]; decide +kernel

theorem checkedPart1Row0089Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0089 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0089 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0089Mark02]; decide +kernel

theorem checkedPart1Row0089Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0089 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0089 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0089Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0089 : indexedFinalGate seedPart1Row0089 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0089) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0089Mark00, checkedPart1Row0089Mark01, checkedPart1Row0089Mark02, checkedPart1Row0089Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0089

theorem checkedPart1Row0090Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0090 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0090 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0090Mark00]; decide +kernel

theorem checkedPart1Row0090Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0090 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0090 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0090Mark01]; decide +kernel

theorem checkedPart1Row0090Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0090 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0090 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0090Mark02]; decide +kernel

theorem checkedPart1Row0090Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0090 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0090 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0090Mark03]; decide +kernel

theorem checkedPart1Row0090Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0090 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0090 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0090Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0090 : indexedFinalGate seedPart1Row0090 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0090) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0090Mark00, checkedPart1Row0090Mark01, checkedPart1Row0090Mark02, checkedPart1Row0090Mark03, checkedPart1Row0090Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0090

theorem checkedPart1Row0091Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0091 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0091 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0091Mark00]; decide +kernel

theorem checkedPart1Row0091Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0091 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0091 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0091Mark01]; decide +kernel

theorem checkedPart1Row0091Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0091 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0091 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0091Mark02]; decide +kernel

theorem checkedPart1Row0091Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0091 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0091 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0091Mark03]; decide +kernel

theorem checkedPart1Row0091Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0091 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0091 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0091Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0091 : indexedFinalGate seedPart1Row0091 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0091) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0091Mark00, checkedPart1Row0091Mark01, checkedPart1Row0091Mark02, checkedPart1Row0091Mark03, checkedPart1Row0091Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0091

theorem checkedPart1Row0092Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0092 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0092 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0092Mark00]; decide +kernel

theorem checkedPart1Row0092Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0092 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0092 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0092Mark01]; decide +kernel

theorem checkedPart1Row0092Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0092 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0092 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0092Mark02]; decide +kernel

theorem checkedPart1Row0092Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0092 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0092 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0092Mark03]; decide +kernel

theorem checkedPart1Row0092Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0092 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0092 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0092Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0092 : indexedFinalGate seedPart1Row0092 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0092) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0092Mark00, checkedPart1Row0092Mark01, checkedPart1Row0092Mark02, checkedPart1Row0092Mark03, checkedPart1Row0092Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0092

theorem checkedPart1Row0093Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0093 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0093 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0093Mark00]; decide +kernel

theorem checkedPart1Row0093Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0093 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0093 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0093Mark01]; decide +kernel

theorem checkedPart1Row0093Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0093 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0093 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0093Mark02]; decide +kernel

theorem checkedPart1Row0093Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0093 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0093 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0093Mark03]; decide +kernel

theorem checkedPart1Row0093Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0093 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0093 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0093Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0093 : indexedFinalGate seedPart1Row0093 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0093) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0093Mark00, checkedPart1Row0093Mark01, checkedPart1Row0093Mark02, checkedPart1Row0093Mark03, checkedPart1Row0093Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0093

theorem checkedPart1Row0094Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0094 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0094 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0094Mark00]; decide +kernel

theorem checkedPart1Row0094Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0094 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0094 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0094Mark01]; decide +kernel

theorem checkedPart1Row0094Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0094 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0094 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0094Mark02]; decide +kernel

theorem checkedPart1Row0094Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0094 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0094 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0094Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0094 : indexedFinalGate seedPart1Row0094 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0094) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0094Mark00, checkedPart1Row0094Mark01, checkedPart1Row0094Mark02, checkedPart1Row0094Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0094

theorem checkedPart1Row0095Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0095 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0095 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0095Mark00]; decide +kernel

theorem checkedPart1Row0095Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0095 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0095 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0095Mark01]; decide +kernel

theorem checkedPart1Row0095Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0095 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0095 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0095Mark02]; decide +kernel

theorem checkedPart1Row0095Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0095 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0095 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0095Mark03]; decide +kernel

theorem checkedPart1Row0095Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0095 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0095 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0095Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0095 : indexedFinalGate seedPart1Row0095 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0095) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0095Mark00, checkedPart1Row0095Mark01, checkedPart1Row0095Mark02, checkedPart1Row0095Mark03, checkedPart1Row0095Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0095

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
