module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1128To1136
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1128Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1128 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1128 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1128Mark00]; decide +kernel

theorem checkedPart2Row1128Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1128 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1128 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1128Mark01]; decide +kernel

theorem checkedPart2Row1128Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1128 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1128 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1128Mark02]; decide +kernel

theorem checkedPart2Row1128Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1128 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1128 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1128Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1128 : indexedFinalGate seedPart2Row1128 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1128) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1128Mark00, checkedPart2Row1128Mark01, checkedPart2Row1128Mark02, checkedPart2Row1128Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1128

theorem checkedPart2Row1129Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1129 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1129 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1129Mark00]; decide +kernel

theorem checkedPart2Row1129Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1129 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1129 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1129Mark01]; decide +kernel

theorem checkedPart2Row1129Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1129 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1129 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1129Mark02]; decide +kernel

theorem checkedPart2Row1129Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1129 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1129 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1129Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1129 : indexedFinalGate seedPart2Row1129 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1129) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1129Mark00, checkedPart2Row1129Mark01, checkedPart2Row1129Mark02, checkedPart2Row1129Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1129

theorem checkedPart2Row1130Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1130 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1130 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1130Mark00]; decide +kernel

theorem checkedPart2Row1130Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1130 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1130 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1130Mark01]; decide +kernel

theorem checkedPart2Row1130Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1130 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1130 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1130Mark02]; decide +kernel

theorem checkedPart2Row1130Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1130 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1130 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1130Mark03]; decide +kernel

theorem checkedPart2Row1130Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1130 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1130 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1130Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1130 : indexedFinalGate seedPart2Row1130 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1130) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1130Mark00, checkedPart2Row1130Mark01, checkedPart2Row1130Mark02, checkedPart2Row1130Mark03, checkedPart2Row1130Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1130

theorem checkedPart2Row1131Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1131 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1131 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1131Mark00]; decide +kernel

theorem checkedPart2Row1131Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1131 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1131 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1131Mark01]; decide +kernel

theorem checkedPart2Row1131Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1131 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1131 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1131Mark02]; decide +kernel

theorem checkedPart2Row1131Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1131 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1131 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1131Mark03]; decide +kernel

theorem checkedPart2Row1131Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1131 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1131 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1131Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1131 : indexedFinalGate seedPart2Row1131 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1131) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1131Mark00, checkedPart2Row1131Mark01, checkedPart2Row1131Mark02, checkedPart2Row1131Mark03, checkedPart2Row1131Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1131

theorem checkedPart2Row1132Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1132 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1132 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1132Mark00]; decide +kernel

theorem checkedPart2Row1132Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1132 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1132 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1132Mark01]; decide +kernel

theorem checkedPart2Row1132Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1132 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1132 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1132Mark02]; decide +kernel

theorem checkedPart2Row1132Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1132 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1132 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1132Mark03]; decide +kernel

theorem checkedPart2Row1132Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1132 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1132 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1132Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1132 : indexedFinalGate seedPart2Row1132 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1132) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1132Mark00, checkedPart2Row1132Mark01, checkedPart2Row1132Mark02, checkedPart2Row1132Mark03, checkedPart2Row1132Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1132

theorem checkedPart2Row1133Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1133 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1133 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1133Mark01]; decide +kernel

theorem checkedPart2Row1133Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1133 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1133 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1133Mark02]; decide +kernel

theorem checkedPart2Row1133Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1133 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1133 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1133Mark03]; decide +kernel

theorem checkedPart2Row1133Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1133 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1133 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1133Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1133 : indexedFinalGate seedPart2Row1133 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1133) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1133Mark01, checkedPart2Row1133Mark02, checkedPart2Row1133Mark03, checkedPart2Row1133Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1133

theorem checkedPart2Row1134Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1134 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1134 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1134Mark00]; decide +kernel

theorem checkedPart2Row1134Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1134 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1134 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1134Mark01]; decide +kernel

theorem checkedPart2Row1134Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1134 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1134 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1134Mark02]; decide +kernel

theorem checkedPart2Row1134Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1134 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1134 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1134Mark03]; decide +kernel

theorem checkedPart2Row1134Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1134 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1134 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1134Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1134 : indexedFinalGate seedPart2Row1134 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1134) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1134Mark00, checkedPart2Row1134Mark01, checkedPart2Row1134Mark02, checkedPart2Row1134Mark03, checkedPart2Row1134Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1134

theorem checkedPart2Row1135Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1135 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1135 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1135Mark00]; decide +kernel

theorem checkedPart2Row1135Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1135 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1135 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1135Mark01]; decide +kernel

theorem checkedPart2Row1135Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1135 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1135 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1135Mark02]; decide +kernel

theorem checkedPart2Row1135Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1135 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1135 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1135Mark03]; decide +kernel

theorem checkedPart2Row1135Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1135 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1135 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1135Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1135 : indexedFinalGate seedPart2Row1135 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1135) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1135Mark00, checkedPart2Row1135Mark01, checkedPart2Row1135Mark02, checkedPart2Row1135Mark03, checkedPart2Row1135Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1135

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
