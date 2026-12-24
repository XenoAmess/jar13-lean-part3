module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1104To1112
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1104Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1104 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1104 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1104Mark01]; decide +kernel

theorem checkedPart2Row1104Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1104 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1104 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1104Mark02]; decide +kernel

theorem checkedPart2Row1104Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1104 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1104 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1104Mark03]; decide +kernel

theorem checkedPart2Row1104Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1104 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1104 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1104Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1104 : indexedFinalGate seedPart2Row1104 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1104) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1104Mark01, checkedPart2Row1104Mark02, checkedPart2Row1104Mark03, checkedPart2Row1104Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1104

theorem checkedPart2Row1105Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1105 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1105 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1105Mark00]; decide +kernel

theorem checkedPart2Row1105Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1105 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1105 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1105Mark01]; decide +kernel

theorem checkedPart2Row1105Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1105 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1105 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1105Mark02]; decide +kernel

theorem checkedPart2Row1105Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1105 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1105 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1105Mark03]; decide +kernel

theorem checkedPart2Row1105Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1105 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1105 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1105Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1105 : indexedFinalGate seedPart2Row1105 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1105) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1105Mark00, checkedPart2Row1105Mark01, checkedPart2Row1105Mark02, checkedPart2Row1105Mark03, checkedPart2Row1105Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1105

theorem checkedPart2Row1106Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1106 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1106 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1106Mark00]; decide +kernel

theorem checkedPart2Row1106Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1106 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1106 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1106Mark01]; decide +kernel

theorem checkedPart2Row1106Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1106 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1106 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1106Mark02]; decide +kernel

theorem checkedPart2Row1106Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1106 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1106 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1106Mark03]; decide +kernel

theorem checkedPart2Row1106Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1106 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1106 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1106Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1106 : indexedFinalGate seedPart2Row1106 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1106) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1106Mark00, checkedPart2Row1106Mark01, checkedPart2Row1106Mark02, checkedPart2Row1106Mark03, checkedPart2Row1106Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1106

theorem checkedPart2Row1107Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1107 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1107 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1107Mark00]; decide +kernel

theorem checkedPart2Row1107Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1107 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1107 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1107Mark01]; decide +kernel

theorem checkedPart2Row1107Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1107 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1107 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1107Mark02]; decide +kernel

theorem checkedPart2Row1107Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1107 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1107 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1107Mark03]; decide +kernel

theorem checkedPart2Row1107Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1107 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1107 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1107Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1107 : indexedFinalGate seedPart2Row1107 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1107) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1107Mark00, checkedPart2Row1107Mark01, checkedPart2Row1107Mark02, checkedPart2Row1107Mark03, checkedPart2Row1107Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1107

theorem checkedPart2Row1108Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1108 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1108 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1108Mark01]; decide +kernel

theorem checkedPart2Row1108Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1108 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1108 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1108Mark02]; decide +kernel

theorem checkedPart2Row1108Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1108 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1108 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1108Mark03]; decide +kernel

theorem checkedPart2Row1108Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1108 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1108 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1108Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1108 : indexedFinalGate seedPart2Row1108 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1108) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1108Mark01, checkedPart2Row1108Mark02, checkedPart2Row1108Mark03, checkedPart2Row1108Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1108

theorem checkedPart2Row1109Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1109 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1109 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1109Mark00]; decide +kernel

theorem checkedPart2Row1109Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1109 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1109 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1109Mark01]; decide +kernel

theorem checkedPart2Row1109Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1109 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1109 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1109Mark02]; decide +kernel

theorem checkedPart2Row1109Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1109 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1109 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1109Mark03]; decide +kernel

theorem checkedPart2Row1109Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1109 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1109 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1109Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1109 : indexedFinalGate seedPart2Row1109 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1109) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1109Mark00, checkedPart2Row1109Mark01, checkedPart2Row1109Mark02, checkedPart2Row1109Mark03, checkedPart2Row1109Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1109

theorem checkedPart2Row1110Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1110 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1110 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1110Mark00]; decide +kernel

theorem checkedPart2Row1110Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1110 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1110 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1110Mark01]; decide +kernel

theorem checkedPart2Row1110Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1110 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1110 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1110Mark02]; decide +kernel

theorem checkedPart2Row1110Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1110 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1110 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1110Mark03]; decide +kernel

theorem checkedPart2Row1110Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1110 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1110 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1110Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1110 : indexedFinalGate seedPart2Row1110 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1110) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1110Mark00, checkedPart2Row1110Mark01, checkedPart2Row1110Mark02, checkedPart2Row1110Mark03, checkedPart2Row1110Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1110

theorem checkedPart2Row1111Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1111 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1111 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1111Mark00]; decide +kernel

theorem checkedPart2Row1111Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1111 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1111 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1111Mark01]; decide +kernel

theorem checkedPart2Row1111Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1111 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1111 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1111Mark02]; decide +kernel

theorem checkedPart2Row1111Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1111 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1111 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1111Mark03]; decide +kernel

theorem checkedPart2Row1111Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1111 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1111 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1111Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1111 : indexedFinalGate seedPart2Row1111 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1111) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1111Mark00, checkedPart2Row1111Mark01, checkedPart2Row1111Mark02, checkedPart2Row1111Mark03, checkedPart2Row1111Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1111

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
