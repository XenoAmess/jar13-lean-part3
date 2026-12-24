module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1160To1168
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1160Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1160 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1160 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1160Mark00]; decide +kernel

theorem checkedPart2Row1160Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1160 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1160 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1160Mark01]; decide +kernel

theorem checkedPart2Row1160Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1160 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1160 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1160Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1160 : indexedFinalGate seedPart2Row1160 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1160) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1160Mark00, checkedPart2Row1160Mark01, checkedPart2Row1160Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1160

theorem checkedPart2Row1161Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1161 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1161 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1161Mark00]; decide +kernel

theorem checkedPart2Row1161Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1161 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1161 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1161Mark01]; decide +kernel

theorem checkedPart2Row1161Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1161 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1161 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1161Mark02]; decide +kernel

theorem checkedPart2Row1161Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1161 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1161 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1161Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1161 : indexedFinalGate seedPart2Row1161 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1161) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1161Mark00, checkedPart2Row1161Mark01, checkedPart2Row1161Mark02, checkedPart2Row1161Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1161

theorem checkedPart2Row1162Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1162 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1162 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1162Mark00]; decide +kernel

theorem checkedPart2Row1162Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1162 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1162 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1162Mark01]; decide +kernel

theorem checkedPart2Row1162Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1162 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1162 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1162Mark02]; decide +kernel

theorem checkedPart2Row1162Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1162 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1162 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1162Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1162 : indexedFinalGate seedPart2Row1162 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1162) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1162Mark00, checkedPart2Row1162Mark01, checkedPart2Row1162Mark02, checkedPart2Row1162Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1162

theorem checkedPart2Row1163Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1163 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1163 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1163Mark00]; decide +kernel

theorem checkedPart2Row1163Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1163 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1163 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1163Mark01]; decide +kernel

theorem checkedPart2Row1163Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1163 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1163 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1163Mark02]; decide +kernel

theorem checkedPart2Row1163Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1163 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1163 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1163Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1163 : indexedFinalGate seedPart2Row1163 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1163) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1163Mark00, checkedPart2Row1163Mark01, checkedPart2Row1163Mark02, checkedPart2Row1163Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1163

theorem checkedPart2Row1164Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1164 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1164 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1164Mark00]; decide +kernel

theorem checkedPart2Row1164Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1164 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1164 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1164Mark01]; decide +kernel

theorem checkedPart2Row1164Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1164 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1164 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1164Mark02]; decide +kernel

theorem checkedPart2Row1164Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1164 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1164 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1164Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1164 : indexedFinalGate seedPart2Row1164 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1164) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1164Mark00, checkedPart2Row1164Mark01, checkedPart2Row1164Mark02, checkedPart2Row1164Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1164

theorem checkedPart2Row1165Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1165 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1165 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1165Mark00]; decide +kernel

theorem checkedPart2Row1165Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1165 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1165 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1165Mark01]; decide +kernel

theorem checkedPart2Row1165Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1165 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1165 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1165Mark02]; decide +kernel

theorem checkedPart2Row1165Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1165 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1165 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1165Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1165 : indexedFinalGate seedPart2Row1165 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1165) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1165Mark00, checkedPart2Row1165Mark01, checkedPart2Row1165Mark02, checkedPart2Row1165Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1165

theorem checkedPart2Row1166Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1166 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1166 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1166Mark00]; decide +kernel

theorem checkedPart2Row1166Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1166 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1166 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1166Mark01]; decide +kernel

theorem checkedPart2Row1166Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1166 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1166 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1166Mark02]; decide +kernel

theorem checkedPart2Row1166Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1166 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1166 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1166Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1166 : indexedFinalGate seedPart2Row1166 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1166) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1166Mark00, checkedPart2Row1166Mark01, checkedPart2Row1166Mark02, checkedPart2Row1166Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1166

theorem checkedPart2Row1167Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1167 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1167 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1167Mark00]; decide +kernel

theorem checkedPart2Row1167Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1167 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1167 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1167Mark01]; decide +kernel

theorem checkedPart2Row1167Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1167 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1167 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1167Mark02]; decide +kernel

theorem checkedPart2Row1167Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1167 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1167 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1167Mark03]; decide +kernel

theorem checkedPart2Row1167Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1167 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1167 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1167Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1167 : indexedFinalGate seedPart2Row1167 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1167) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1167Mark00, checkedPart2Row1167Mark01, checkedPart2Row1167Mark02, checkedPart2Row1167Mark03, checkedPart2Row1167Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1167

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
