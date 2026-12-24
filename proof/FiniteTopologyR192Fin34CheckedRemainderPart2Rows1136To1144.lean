module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1136To1144
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1136Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1136 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1136 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1136Mark00]; decide +kernel

theorem checkedPart2Row1136Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1136 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1136 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1136Mark01]; decide +kernel

theorem checkedPart2Row1136Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1136 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1136 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1136Mark02]; decide +kernel

theorem checkedPart2Row1136Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1136 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1136 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1136Mark03]; decide +kernel

theorem checkedPart2Row1136Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1136 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1136 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1136Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1136 : indexedFinalGate seedPart2Row1136 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1136) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1136Mark00, checkedPart2Row1136Mark01, checkedPart2Row1136Mark02, checkedPart2Row1136Mark03, checkedPart2Row1136Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1136

theorem checkedPart2Row1137Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1137 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1137 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1137Mark01]; decide +kernel

theorem checkedPart2Row1137Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1137 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1137 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1137Mark02]; decide +kernel

theorem checkedPart2Row1137Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1137 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1137 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1137Mark03]; decide +kernel

theorem checkedPart2Row1137Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1137 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1137 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1137Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1137 : indexedFinalGate seedPart2Row1137 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1137) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1137Mark01, checkedPart2Row1137Mark02, checkedPart2Row1137Mark03, checkedPart2Row1137Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1137

theorem checkedPart2Row1138Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1138 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1138 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1138Mark00]; decide +kernel

theorem checkedPart2Row1138Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1138 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1138 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1138Mark01]; decide +kernel

theorem checkedPart2Row1138Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1138 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1138 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1138Mark02]; decide +kernel

theorem checkedPart2Row1138Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1138 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1138 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1138Mark03]; decide +kernel

theorem checkedPart2Row1138Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1138 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1138 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1138Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1138 : indexedFinalGate seedPart2Row1138 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1138) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1138Mark00, checkedPart2Row1138Mark01, checkedPart2Row1138Mark02, checkedPart2Row1138Mark03, checkedPart2Row1138Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1138

theorem checkedPart2Row1139Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1139 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1139 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1139Mark00]; decide +kernel

theorem checkedPart2Row1139Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1139 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1139 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1139Mark01]; decide +kernel

theorem checkedPart2Row1139Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1139 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1139 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1139Mark02]; decide +kernel

theorem checkedPart2Row1139Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1139 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1139 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1139Mark03]; decide +kernel

theorem checkedPart2Row1139Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1139 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1139 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1139Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1139 : indexedFinalGate seedPart2Row1139 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1139) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1139Mark00, checkedPart2Row1139Mark01, checkedPart2Row1139Mark02, checkedPart2Row1139Mark03, checkedPart2Row1139Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1139

theorem checkedPart2Row1140Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1140 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1140 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1140Mark00]; decide +kernel

theorem checkedPart2Row1140Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1140 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1140 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1140Mark01]; decide +kernel

theorem checkedPart2Row1140Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1140 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1140 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1140Mark02]; decide +kernel

theorem checkedPart2Row1140Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1140 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1140 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1140Mark03]; decide +kernel

theorem checkedPart2Row1140Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1140 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1140 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1140Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1140 : indexedFinalGate seedPart2Row1140 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1140) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1140Mark00, checkedPart2Row1140Mark01, checkedPart2Row1140Mark02, checkedPart2Row1140Mark03, checkedPart2Row1140Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1140

theorem checkedPart2Row1141Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1141 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1141 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1141Mark00]; decide +kernel

theorem checkedPart2Row1141Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1141 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1141 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1141Mark01]; decide +kernel

theorem checkedPart2Row1141Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1141 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1141 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1141Mark02]; decide +kernel

theorem checkedPart2Row1141Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1141 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1141 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1141Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1141 : indexedFinalGate seedPart2Row1141 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1141) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1141Mark00, checkedPart2Row1141Mark01, checkedPart2Row1141Mark02, checkedPart2Row1141Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1141

theorem checkedPart2Row1142Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1142 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1142 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1142Mark00]; decide +kernel

theorem checkedPart2Row1142Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1142 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1142 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1142Mark01]; decide +kernel

theorem checkedPart2Row1142Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1142 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1142 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1142Mark02]; decide +kernel

theorem checkedPart2Row1142Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1142 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1142 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1142Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1142 : indexedFinalGate seedPart2Row1142 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1142) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1142Mark00, checkedPart2Row1142Mark01, checkedPart2Row1142Mark02, checkedPart2Row1142Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1142

theorem checkedPart2Row1143Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1143 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1143 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1143Mark00]; decide +kernel

theorem checkedPart2Row1143Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1143 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1143 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1143Mark01]; decide +kernel

theorem checkedPart2Row1143Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1143 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1143 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1143Mark02]; decide +kernel

theorem checkedPart2Row1143Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1143 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1143 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1143Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1143 : indexedFinalGate seedPart2Row1143 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1143) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1143Mark00, checkedPart2Row1143Mark01, checkedPart2Row1143Mark02, checkedPart2Row1143Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1143

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
