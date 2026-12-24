module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1080To1088
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1080Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1080 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1080 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1080Mark00]; decide +kernel

theorem checkedPart2Row1080Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1080 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1080 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1080Mark01]; decide +kernel

theorem checkedPart2Row1080Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1080 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1080 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1080Mark02]; decide +kernel

theorem checkedPart2Row1080Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1080 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1080 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1080Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1080 : indexedFinalGate seedPart2Row1080 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1080) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1080Mark00, checkedPart2Row1080Mark01, checkedPart2Row1080Mark02, checkedPart2Row1080Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1080

theorem checkedPart2Row1081Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1081 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1081 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1081Mark00]; decide +kernel

theorem checkedPart2Row1081Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1081 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1081 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1081Mark01]; decide +kernel

theorem checkedPart2Row1081Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1081 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1081 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1081Mark02]; decide +kernel

theorem checkedPart2Row1081Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1081 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1081 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1081Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1081 : indexedFinalGate seedPart2Row1081 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1081) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1081Mark00, checkedPart2Row1081Mark01, checkedPart2Row1081Mark02, checkedPart2Row1081Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1081

theorem checkedPart2Row1082Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1082 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1082 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1082Mark01]; decide +kernel

theorem checkedPart2Row1082Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1082 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1082 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1082Mark02]; decide +kernel

theorem checkedPart2Row1082Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1082 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1082 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1082Mark03]; decide +kernel

theorem checkedPart2Row1082Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1082 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1082 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1082Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1082 : indexedFinalGate seedPart2Row1082 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1082) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1082Mark01, checkedPart2Row1082Mark02, checkedPart2Row1082Mark03, checkedPart2Row1082Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1082

theorem checkedPart2Row1083Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1083 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1083 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1083Mark00]; decide +kernel

theorem checkedPart2Row1083Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1083 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1083 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1083Mark01]; decide +kernel

theorem checkedPart2Row1083Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1083 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1083 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1083Mark02]; decide +kernel

theorem checkedPart2Row1083Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1083 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1083 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1083Mark03]; decide +kernel

theorem checkedPart2Row1083Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1083 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1083 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1083Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1083 : indexedFinalGate seedPart2Row1083 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1083) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1083Mark00, checkedPart2Row1083Mark01, checkedPart2Row1083Mark02, checkedPart2Row1083Mark03, checkedPart2Row1083Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1083

theorem checkedPart2Row1084Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1084 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1084 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1084Mark00]; decide +kernel

theorem checkedPart2Row1084Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1084 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1084 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1084Mark01]; decide +kernel

theorem checkedPart2Row1084Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1084 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1084 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1084Mark02]; decide +kernel

theorem checkedPart2Row1084Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1084 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1084 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1084Mark03]; decide +kernel

theorem checkedPart2Row1084Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1084 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1084 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1084Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1084 : indexedFinalGate seedPart2Row1084 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1084) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1084Mark00, checkedPart2Row1084Mark01, checkedPart2Row1084Mark02, checkedPart2Row1084Mark03, checkedPart2Row1084Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1084

theorem checkedPart2Row1085Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1085 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1085 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1085Mark00]; decide +kernel

theorem checkedPart2Row1085Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1085 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1085 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1085Mark01]; decide +kernel

theorem checkedPart2Row1085Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1085 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1085 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1085Mark02]; decide +kernel

theorem checkedPart2Row1085Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1085 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1085 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1085Mark03]; decide +kernel

theorem checkedPart2Row1085Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1085 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1085 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1085Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1085 : indexedFinalGate seedPart2Row1085 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1085) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1085Mark00, checkedPart2Row1085Mark01, checkedPart2Row1085Mark02, checkedPart2Row1085Mark03, checkedPart2Row1085Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1085

theorem checkedPart2Row1086Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1086 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1086 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1086Mark00]; decide +kernel

theorem checkedPart2Row1086Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1086 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1086 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1086Mark01]; decide +kernel

theorem checkedPart2Row1086Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1086 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1086 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1086Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1086 : indexedFinalGate seedPart2Row1086 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1086) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1086Mark00, checkedPart2Row1086Mark01, checkedPart2Row1086Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1086

theorem checkedPart2Row1087Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1087 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1087 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1087Mark00]; decide +kernel

theorem checkedPart2Row1087Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1087 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1087 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1087Mark01]; decide +kernel

theorem checkedPart2Row1087Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1087 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1087 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1087Mark02]; decide +kernel

theorem checkedPart2Row1087Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1087 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1087 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1087Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1087 : indexedFinalGate seedPart2Row1087 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1087) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1087Mark00, checkedPart2Row1087Mark01, checkedPart2Row1087Mark02, checkedPart2Row1087Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1087

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
