module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1120To1128
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1120Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1120 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1120 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1120Mark00]; decide +kernel

theorem checkedPart2Row1120Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1120 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1120 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1120Mark01]; decide +kernel

theorem checkedPart2Row1120Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1120 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1120 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1120Mark02]; decide +kernel

theorem checkedPart2Row1120Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1120 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1120 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1120Mark03]; decide +kernel

theorem checkedPart2Row1120Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1120 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1120 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1120Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1120 : indexedFinalGate seedPart2Row1120 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1120) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1120Mark00, checkedPart2Row1120Mark01, checkedPart2Row1120Mark02, checkedPart2Row1120Mark03, checkedPart2Row1120Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1120

theorem checkedPart2Row1121Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1121 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1121 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1121Mark00]; decide +kernel

theorem checkedPart2Row1121Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1121 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1121 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1121Mark01]; decide +kernel

theorem checkedPart2Row1121Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1121 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1121 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1121Mark02]; decide +kernel

theorem checkedPart2Row1121Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1121 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1121 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1121Mark03]; decide +kernel

theorem checkedPart2Row1121Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1121 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1121 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1121Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1121 : indexedFinalGate seedPart2Row1121 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1121) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1121Mark00, checkedPart2Row1121Mark01, checkedPart2Row1121Mark02, checkedPart2Row1121Mark03, checkedPart2Row1121Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1121

theorem checkedPart2Row1122Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1122 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1122 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1122Mark00]; decide +kernel

theorem checkedPart2Row1122Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1122 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1122 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1122Mark01]; decide +kernel

theorem checkedPart2Row1122Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1122 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1122 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1122Mark02]; decide +kernel

theorem checkedPart2Row1122Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1122 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1122 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1122Mark03]; decide +kernel

theorem checkedPart2Row1122Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1122 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1122 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1122Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1122 : indexedFinalGate seedPart2Row1122 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1122) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1122Mark00, checkedPart2Row1122Mark01, checkedPart2Row1122Mark02, checkedPart2Row1122Mark03, checkedPart2Row1122Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1122

theorem checkedPart2Row1123Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1123 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1123 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1123Mark00]; decide +kernel

theorem checkedPart2Row1123Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1123 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1123 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1123Mark01]; decide +kernel

theorem checkedPart2Row1123Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1123 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1123 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1123Mark02]; decide +kernel

theorem checkedPart2Row1123Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1123 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1123 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1123Mark03]; decide +kernel

theorem checkedPart2Row1123Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1123 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1123 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1123Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1123 : indexedFinalGate seedPart2Row1123 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1123) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1123Mark00, checkedPart2Row1123Mark01, checkedPart2Row1123Mark02, checkedPart2Row1123Mark03, checkedPart2Row1123Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1123

theorem checkedPart2Row1124Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1124 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1124 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1124Mark01]; decide +kernel

theorem checkedPart2Row1124Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1124 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1124 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1124Mark02]; decide +kernel

theorem checkedPart2Row1124Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1124 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1124 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1124Mark03]; decide +kernel

theorem checkedPart2Row1124Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1124 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1124 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1124Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1124 : indexedFinalGate seedPart2Row1124 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1124) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1124Mark01, checkedPart2Row1124Mark02, checkedPart2Row1124Mark03, checkedPart2Row1124Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1124

theorem checkedPart2Row1125Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1125 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1125 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1125Mark00]; decide +kernel

theorem checkedPart2Row1125Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1125 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1125 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1125Mark01]; decide +kernel

theorem checkedPart2Row1125Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1125 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1125 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1125Mark02]; decide +kernel

theorem checkedPart2Row1125Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1125 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1125 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1125Mark03]; decide +kernel

theorem checkedPart2Row1125Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1125 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1125 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1125Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1125 : indexedFinalGate seedPart2Row1125 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1125) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1125Mark00, checkedPart2Row1125Mark01, checkedPart2Row1125Mark02, checkedPart2Row1125Mark03, checkedPart2Row1125Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1125

theorem checkedPart2Row1126Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1126 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1126 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1126Mark00]; decide +kernel

theorem checkedPart2Row1126Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1126 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1126 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1126Mark01]; decide +kernel

theorem checkedPart2Row1126Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1126 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1126 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1126Mark02]; decide +kernel

theorem checkedPart2Row1126Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1126 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1126 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1126Mark03]; decide +kernel

theorem checkedPart2Row1126Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1126 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1126 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1126Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1126 : indexedFinalGate seedPart2Row1126 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1126) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1126Mark00, checkedPart2Row1126Mark01, checkedPart2Row1126Mark02, checkedPart2Row1126Mark03, checkedPart2Row1126Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1126

theorem checkedPart2Row1127Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1127 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1127 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1127Mark00]; decide +kernel

theorem checkedPart2Row1127Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1127 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1127 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1127Mark01]; decide +kernel

theorem checkedPart2Row1127Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1127 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1127 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1127Mark02]; decide +kernel

theorem checkedPart2Row1127Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1127 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1127 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1127Mark03]; decide +kernel

theorem checkedPart2Row1127Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1127 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1127 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1127Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1127 : indexedFinalGate seedPart2Row1127 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1127) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1127Mark00, checkedPart2Row1127Mark01, checkedPart2Row1127Mark02, checkedPart2Row1127Mark03, checkedPart2Row1127Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1127

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
