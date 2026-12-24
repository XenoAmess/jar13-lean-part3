module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1088To1096
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1088Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1088 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1088 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1088Mark00]; decide +kernel

theorem checkedPart2Row1088Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1088 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1088 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1088Mark01]; decide +kernel

theorem checkedPart2Row1088Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1088 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1088 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1088Mark02]; decide +kernel

theorem checkedPart2Row1088Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1088 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1088 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1088Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1088 : indexedFinalGate seedPart2Row1088 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1088) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1088Mark00, checkedPart2Row1088Mark01, checkedPart2Row1088Mark02, checkedPart2Row1088Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1088

theorem checkedPart2Row1089Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1089 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1089 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1089Mark00]; decide +kernel

theorem checkedPart2Row1089Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1089 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1089 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1089Mark01]; decide +kernel

theorem checkedPart2Row1089Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1089 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1089 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1089Mark02]; decide +kernel

theorem checkedPart2Row1089Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1089 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1089 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1089Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1089 : indexedFinalGate seedPart2Row1089 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1089) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1089Mark00, checkedPart2Row1089Mark01, checkedPart2Row1089Mark02, checkedPart2Row1089Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1089

theorem checkedPart2Row1090Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1090 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1090 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1090Mark00]; decide +kernel

theorem checkedPart2Row1090Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1090 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1090 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1090Mark01]; decide +kernel

theorem checkedPart2Row1090Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1090 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1090 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1090Mark02]; decide +kernel

theorem checkedPart2Row1090Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1090 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1090 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1090Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1090 : indexedFinalGate seedPart2Row1090 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1090) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1090Mark00, checkedPart2Row1090Mark01, checkedPart2Row1090Mark02, checkedPart2Row1090Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1090

theorem checkedPart2Row1091Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1091 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1091 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1091Mark00]; decide +kernel

theorem checkedPart2Row1091Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1091 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1091 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1091Mark01]; decide +kernel

theorem checkedPart2Row1091Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1091 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1091 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1091Mark02]; decide +kernel

theorem checkedPart2Row1091Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1091 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1091 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1091Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1091 : indexedFinalGate seedPart2Row1091 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1091) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1091Mark00, checkedPart2Row1091Mark01, checkedPart2Row1091Mark02, checkedPart2Row1091Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1091

theorem checkedPart2Row1092Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1092 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1092 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1092Mark00]; decide +kernel

theorem checkedPart2Row1092Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1092 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1092 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1092Mark01]; decide +kernel

theorem checkedPart2Row1092Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1092 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1092 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1092Mark02]; decide +kernel

theorem checkedPart2Row1092Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1092 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1092 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1092Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1092 : indexedFinalGate seedPart2Row1092 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1092) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1092Mark00, checkedPart2Row1092Mark01, checkedPart2Row1092Mark02, checkedPart2Row1092Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1092

theorem checkedPart2Row1093Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1093 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1093 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1093Mark00]; decide +kernel

theorem checkedPart2Row1093Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1093 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1093 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1093Mark01]; decide +kernel

theorem checkedPart2Row1093Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1093 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1093 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1093Mark02]; decide +kernel

theorem checkedPart2Row1093Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1093 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1093 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1093Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1093 : indexedFinalGate seedPart2Row1093 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1093) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1093Mark00, checkedPart2Row1093Mark01, checkedPart2Row1093Mark02, checkedPart2Row1093Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1093

theorem checkedPart2Row1094Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1094 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1094 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1094Mark00]; decide +kernel

theorem checkedPart2Row1094Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1094 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1094 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1094Mark01]; decide +kernel

theorem checkedPart2Row1094Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1094 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1094 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1094Mark02]; decide +kernel

theorem checkedPart2Row1094Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1094 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1094 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1094Mark03]; decide +kernel

theorem checkedPart2Row1094Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1094 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1094 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1094Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1094 : indexedFinalGate seedPart2Row1094 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1094) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1094Mark00, checkedPart2Row1094Mark01, checkedPart2Row1094Mark02, checkedPart2Row1094Mark03, checkedPart2Row1094Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1094

theorem checkedPart2Row1095Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1095 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1095 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1095Mark00]; decide +kernel

theorem checkedPart2Row1095Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1095 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1095 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1095Mark01]; decide +kernel

theorem checkedPart2Row1095Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1095 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1095 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1095Mark02]; decide +kernel

theorem checkedPart2Row1095Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1095 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1095 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1095Mark03]; decide +kernel

theorem checkedPart2Row1095Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1095 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1095 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1095Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1095 : indexedFinalGate seedPart2Row1095 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1095) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1095Mark00, checkedPart2Row1095Mark01, checkedPart2Row1095Mark02, checkedPart2Row1095Mark03, checkedPart2Row1095Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1095

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
