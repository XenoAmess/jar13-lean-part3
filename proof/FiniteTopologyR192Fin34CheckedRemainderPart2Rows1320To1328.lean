module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1320To1328
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1320Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1320 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1320 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1320Mark00]; decide +kernel

theorem checkedPart2Row1320Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1320 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1320 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1320Mark01]; decide +kernel

theorem checkedPart2Row1320Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1320 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1320 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1320Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1320 : indexedFinalGate seedPart2Row1320 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1320) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1320Mark00, checkedPart2Row1320Mark01, checkedPart2Row1320Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1320

theorem checkedPart2Row1321Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1321 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1321 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1321Mark00]; decide +kernel

theorem checkedPart2Row1321Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1321 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1321 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1321Mark01]; decide +kernel

theorem checkedPart2Row1321Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1321 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1321 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1321Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1321 : indexedFinalGate seedPart2Row1321 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1321) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1321Mark00, checkedPart2Row1321Mark01, checkedPart2Row1321Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1321

theorem checkedPart2Row1322Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1322 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1322 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1322Mark00]; decide +kernel

theorem checkedPart2Row1322Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1322 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1322 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1322Mark01]; decide +kernel

theorem checkedPart2Row1322Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1322 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1322 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1322Mark02]; decide +kernel

theorem checkedPart2Row1322Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1322 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1322 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1322Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1322 : indexedFinalGate seedPart2Row1322 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1322) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1322Mark00, checkedPart2Row1322Mark01, checkedPart2Row1322Mark02, checkedPart2Row1322Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1322

theorem checkedPart2Row1323Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1323 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1323 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1323Mark00]; decide +kernel

theorem checkedPart2Row1323Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1323 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1323 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1323Mark01]; decide +kernel

theorem checkedPart2Row1323Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1323 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1323 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1323Mark02]; decide +kernel

theorem checkedPart2Row1323Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1323 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1323 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1323Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1323 : indexedFinalGate seedPart2Row1323 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1323) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1323Mark00, checkedPart2Row1323Mark01, checkedPart2Row1323Mark02, checkedPart2Row1323Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1323

theorem checkedPart2Row1324Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1324 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1324 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1324Mark00]; decide +kernel

theorem checkedPart2Row1324Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1324 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1324 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1324Mark01]; decide +kernel

theorem checkedPart2Row1324Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1324 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1324 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1324Mark02]; decide +kernel

theorem checkedPart2Row1324Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1324 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1324 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1324Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1324 : indexedFinalGate seedPart2Row1324 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1324) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1324Mark00, checkedPart2Row1324Mark01, checkedPart2Row1324Mark02, checkedPart2Row1324Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1324

theorem checkedPart2Row1325Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1325 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1325 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1325Mark00]; decide +kernel

theorem checkedPart2Row1325Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1325 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1325 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1325Mark01]; decide +kernel

theorem checkedPart2Row1325Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1325 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1325 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1325Mark02]; decide +kernel

theorem checkedPart2Row1325Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1325 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1325 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1325Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1325 : indexedFinalGate seedPart2Row1325 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1325) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1325Mark00, checkedPart2Row1325Mark01, checkedPart2Row1325Mark02, checkedPart2Row1325Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1325

theorem checkedPart2Row1326Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1326 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1326 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1326Mark00]; decide +kernel

theorem checkedPart2Row1326Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1326 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1326 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1326Mark01]; decide +kernel

theorem checkedPart2Row1326Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1326 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1326 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1326Mark02]; decide +kernel

theorem checkedPart2Row1326Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1326 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1326 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1326Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1326 : indexedFinalGate seedPart2Row1326 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1326) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1326Mark00, checkedPart2Row1326Mark01, checkedPart2Row1326Mark02, checkedPart2Row1326Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1326

theorem checkedPart2Row1327Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1327 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1327 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1327Mark00]; decide +kernel

theorem checkedPart2Row1327Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1327 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1327 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1327Mark01]; decide +kernel

theorem checkedPart2Row1327Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1327 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1327 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1327Mark02]; decide +kernel

theorem checkedPart2Row1327Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1327 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1327 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1327Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1327 : indexedFinalGate seedPart2Row1327 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1327) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1327Mark00, checkedPart2Row1327Mark01, checkedPart2Row1327Mark02, checkedPart2Row1327Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1327

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
