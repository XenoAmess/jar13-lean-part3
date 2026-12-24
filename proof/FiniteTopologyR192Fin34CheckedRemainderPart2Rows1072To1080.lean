module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1072To1080
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1072Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1072 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1072 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1072Mark00]; decide +kernel

theorem checkedPart2Row1072Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1072 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1072 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1072Mark01]; decide +kernel

theorem checkedPart2Row1072Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1072 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1072 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1072Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1072 : indexedFinalGate seedPart2Row1072 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1072) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1072Mark00, checkedPart2Row1072Mark01, checkedPart2Row1072Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1072

theorem checkedPart2Row1073Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1073 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1073 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1073Mark00]; decide +kernel

theorem checkedPart2Row1073Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1073 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1073 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1073Mark01]; decide +kernel

theorem checkedPart2Row1073Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1073 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1073 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1073Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1073 : indexedFinalGate seedPart2Row1073 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1073) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1073Mark00, checkedPart2Row1073Mark01, checkedPart2Row1073Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1073

theorem checkedPart2Row1074Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1074 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1074 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1074Mark00]; decide +kernel

theorem checkedPart2Row1074Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1074 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1074 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1074Mark01]; decide +kernel

theorem checkedPart2Row1074Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1074 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1074 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1074Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1074 : indexedFinalGate seedPart2Row1074 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1074) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1074Mark00, checkedPart2Row1074Mark01, checkedPart2Row1074Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1074

theorem checkedPart2Row1075Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1075 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1075 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1075Mark00]; decide +kernel

theorem checkedPart2Row1075Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1075 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1075 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1075Mark01]; decide +kernel

theorem checkedPart2Row1075Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1075 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1075 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1075Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1075 : indexedFinalGate seedPart2Row1075 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1075) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1075Mark00, checkedPart2Row1075Mark01, checkedPart2Row1075Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1075

theorem checkedPart2Row1076Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1076 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1076 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1076Mark00]; decide +kernel

theorem checkedPart2Row1076Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1076 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1076 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1076Mark01]; decide +kernel

theorem checkedPart2Row1076Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1076 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1076 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1076Mark02]; decide +kernel

theorem checkedPart2Row1076Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1076 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1076 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1076Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1076 : indexedFinalGate seedPart2Row1076 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1076) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1076Mark00, checkedPart2Row1076Mark01, checkedPart2Row1076Mark02, checkedPart2Row1076Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1076

theorem checkedPart2Row1077Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1077 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1077 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1077Mark00]; decide +kernel

theorem checkedPart2Row1077Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1077 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1077 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1077Mark01]; decide +kernel

theorem checkedPart2Row1077Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1077 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1077 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1077Mark02]; decide +kernel

theorem checkedPart2Row1077Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1077 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1077 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1077Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1077 : indexedFinalGate seedPart2Row1077 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1077) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1077Mark00, checkedPart2Row1077Mark01, checkedPart2Row1077Mark02, checkedPart2Row1077Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1077

theorem checkedPart2Row1078Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1078 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1078 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1078Mark00]; decide +kernel

theorem checkedPart2Row1078Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1078 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1078 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1078Mark01]; decide +kernel

theorem checkedPart2Row1078Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1078 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1078 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1078Mark02]; decide +kernel

theorem checkedPart2Row1078Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1078 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1078 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1078Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1078 : indexedFinalGate seedPart2Row1078 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1078) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1078Mark00, checkedPart2Row1078Mark01, checkedPart2Row1078Mark02, checkedPart2Row1078Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1078

theorem checkedPart2Row1079Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1079 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1079 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1079Mark00]; decide +kernel

theorem checkedPart2Row1079Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1079 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1079 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1079Mark01]; decide +kernel

theorem checkedPart2Row1079Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1079 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1079 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1079Mark02]; decide +kernel

theorem checkedPart2Row1079Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1079 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1079 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1079Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1079 : indexedFinalGate seedPart2Row1079 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1079) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1079Mark00, checkedPart2Row1079Mark01, checkedPart2Row1079Mark02, checkedPart2Row1079Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1079

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
