module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1288To1296
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1288Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1288 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1288 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1288Mark00]; decide +kernel

theorem checkedPart2Row1288Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1288 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1288 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1288Mark01]; decide +kernel

theorem checkedPart2Row1288Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1288 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1288 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1288Mark02]; decide +kernel

theorem checkedPart2Row1288Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1288 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1288 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1288Mark03]; decide +kernel

theorem checkedPart2Row1288Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1288 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1288 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1288Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1288 : indexedFinalGate seedPart2Row1288 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1288) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1288Mark00, checkedPart2Row1288Mark01, checkedPart2Row1288Mark02, checkedPart2Row1288Mark03, checkedPart2Row1288Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1288

theorem checkedPart2Row1289Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1289 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1289 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1289Mark00]; decide +kernel

theorem checkedPart2Row1289Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1289 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1289 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1289Mark01]; decide +kernel

theorem checkedPart2Row1289Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1289 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1289 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1289Mark02]; decide +kernel

theorem checkedPart2Row1289Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1289 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1289 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1289Mark03]; decide +kernel

theorem checkedPart2Row1289Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1289 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1289 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1289Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1289 : indexedFinalGate seedPart2Row1289 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1289) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1289Mark00, checkedPart2Row1289Mark01, checkedPart2Row1289Mark02, checkedPart2Row1289Mark03, checkedPart2Row1289Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1289

theorem checkedPart2Row1290Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1290 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1290 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1290Mark01]; decide +kernel

theorem checkedPart2Row1290Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1290 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1290 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1290Mark02]; decide +kernel

theorem checkedPart2Row1290Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1290 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1290 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1290Mark03]; decide +kernel

theorem checkedPart2Row1290Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1290 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1290 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1290Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1290 : indexedFinalGate seedPart2Row1290 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1290) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1290Mark01, checkedPart2Row1290Mark02, checkedPart2Row1290Mark03, checkedPart2Row1290Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1290

theorem checkedPart2Row1291Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1291 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1291 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1291Mark00]; decide +kernel

theorem checkedPart2Row1291Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1291 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1291 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1291Mark01]; decide +kernel

theorem checkedPart2Row1291Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1291 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1291 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1291Mark02]; decide +kernel

theorem checkedPart2Row1291Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1291 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1291 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1291Mark03]; decide +kernel

theorem checkedPart2Row1291Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1291 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1291 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1291Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1291 : indexedFinalGate seedPart2Row1291 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1291) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1291Mark00, checkedPart2Row1291Mark01, checkedPart2Row1291Mark02, checkedPart2Row1291Mark03, checkedPart2Row1291Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1291

theorem checkedPart2Row1292Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1292 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1292 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1292Mark00]; decide +kernel

theorem checkedPart2Row1292Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1292 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1292 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1292Mark01]; decide +kernel

theorem checkedPart2Row1292Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1292 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1292 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1292Mark02]; decide +kernel

theorem checkedPart2Row1292Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1292 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1292 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1292Mark03]; decide +kernel

theorem checkedPart2Row1292Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1292 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1292 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1292Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1292 : indexedFinalGate seedPart2Row1292 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1292) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1292Mark00, checkedPart2Row1292Mark01, checkedPart2Row1292Mark02, checkedPart2Row1292Mark03, checkedPart2Row1292Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1292

theorem checkedPart2Row1293Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1293 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1293 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1293Mark00]; decide +kernel

theorem checkedPart2Row1293Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1293 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1293 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1293Mark01]; decide +kernel

theorem checkedPart2Row1293Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1293 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1293 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1293Mark02]; decide +kernel

theorem checkedPart2Row1293Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1293 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1293 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1293Mark03]; decide +kernel

theorem checkedPart2Row1293Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1293 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1293 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1293Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1293 : indexedFinalGate seedPart2Row1293 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1293) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1293Mark00, checkedPart2Row1293Mark01, checkedPart2Row1293Mark02, checkedPart2Row1293Mark03, checkedPart2Row1293Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1293

theorem checkedPart2Row1294Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1294 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1294 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1294Mark00]; decide +kernel

theorem checkedPart2Row1294Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1294 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1294 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1294Mark01]; decide +kernel

theorem checkedPart2Row1294Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1294 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1294 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1294Mark02]; decide +kernel

theorem checkedPart2Row1294Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1294 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1294 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1294Mark03]; decide +kernel

theorem checkedPart2Row1294Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1294 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1294 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1294Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1294 : indexedFinalGate seedPart2Row1294 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1294) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1294Mark00, checkedPart2Row1294Mark01, checkedPart2Row1294Mark02, checkedPart2Row1294Mark03, checkedPart2Row1294Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1294

theorem checkedPart2Row1295Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1295 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1295 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1295Mark00]; decide +kernel

theorem checkedPart2Row1295Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1295 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1295 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1295Mark01]; decide +kernel

theorem checkedPart2Row1295Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1295 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1295 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1295Mark02]; decide +kernel

theorem checkedPart2Row1295Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1295 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1295 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1295Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1295 : indexedFinalGate seedPart2Row1295 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1295) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1295Mark00, checkedPart2Row1295Mark01, checkedPart2Row1295Mark02, checkedPart2Row1295Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1295

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
