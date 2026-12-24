module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1296To1304
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1296Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1296 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1296 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1296Mark00]; decide +kernel

theorem checkedPart2Row1296Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1296 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1296 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1296Mark01]; decide +kernel

theorem checkedPart2Row1296Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1296 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1296 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1296Mark02]; decide +kernel

theorem checkedPart2Row1296Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1296 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1296 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1296Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1296 : indexedFinalGate seedPart2Row1296 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1296) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1296Mark00, checkedPart2Row1296Mark01, checkedPart2Row1296Mark02, checkedPart2Row1296Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1296

theorem checkedPart2Row1297Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1297 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1297 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1297Mark00]; decide +kernel

theorem checkedPart2Row1297Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1297 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1297 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1297Mark01]; decide +kernel

theorem checkedPart2Row1297Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1297 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1297 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1297Mark02]; decide +kernel

theorem checkedPart2Row1297Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1297 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1297 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1297Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1297 : indexedFinalGate seedPart2Row1297 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1297) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1297Mark00, checkedPart2Row1297Mark01, checkedPart2Row1297Mark02, checkedPart2Row1297Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1297

theorem checkedPart2Row1298Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1298 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1298 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1298Mark00]; decide +kernel

theorem checkedPart2Row1298Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1298 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1298 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1298Mark01]; decide +kernel

theorem checkedPart2Row1298Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1298 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1298 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1298Mark02]; decide +kernel

theorem checkedPart2Row1298Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1298 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1298 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1298Mark03]; decide +kernel

theorem checkedPart2Row1298Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1298 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1298 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1298Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1298 : indexedFinalGate seedPart2Row1298 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1298) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1298Mark00, checkedPart2Row1298Mark01, checkedPart2Row1298Mark02, checkedPart2Row1298Mark03, checkedPart2Row1298Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1298

theorem checkedPart2Row1299Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1299 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1299 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1299Mark00]; decide +kernel

theorem checkedPart2Row1299Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1299 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1299 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1299Mark01]; decide +kernel

theorem checkedPart2Row1299Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1299 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1299 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1299Mark02]; decide +kernel

theorem checkedPart2Row1299Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1299 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1299 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1299Mark03]; decide +kernel

theorem checkedPart2Row1299Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1299 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1299 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1299Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1299 : indexedFinalGate seedPart2Row1299 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1299) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1299Mark00, checkedPart2Row1299Mark01, checkedPart2Row1299Mark02, checkedPart2Row1299Mark03, checkedPart2Row1299Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1299

theorem checkedPart2Row1300Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1300 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1300 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1300Mark00]; decide +kernel

theorem checkedPart2Row1300Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1300 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1300 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1300Mark01]; decide +kernel

theorem checkedPart2Row1300Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1300 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1300 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1300Mark02]; decide +kernel

theorem checkedPart2Row1300Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1300 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1300 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1300Mark03]; decide +kernel

theorem checkedPart2Row1300Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1300 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1300 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1300Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1300 : indexedFinalGate seedPart2Row1300 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1300) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1300Mark00, checkedPart2Row1300Mark01, checkedPart2Row1300Mark02, checkedPart2Row1300Mark03, checkedPart2Row1300Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1300

theorem checkedPart2Row1301Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1301 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1301 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1301Mark00]; decide +kernel

theorem checkedPart2Row1301Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1301 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1301 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1301Mark01]; decide +kernel

theorem checkedPart2Row1301Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1301 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1301 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1301Mark02]; decide +kernel

theorem checkedPart2Row1301Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1301 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1301 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1301Mark03]; decide +kernel

theorem checkedPart2Row1301Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1301 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1301 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1301Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1301 : indexedFinalGate seedPart2Row1301 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1301) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1301Mark00, checkedPart2Row1301Mark01, checkedPart2Row1301Mark02, checkedPart2Row1301Mark03, checkedPart2Row1301Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1301

theorem checkedPart2Row1302Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1302 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1302 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1302Mark01]; decide +kernel

theorem checkedPart2Row1302Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1302 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1302 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1302Mark02]; decide +kernel

theorem checkedPart2Row1302Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1302 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1302 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1302Mark03]; decide +kernel

theorem checkedPart2Row1302Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1302 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1302 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1302Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1302 : indexedFinalGate seedPart2Row1302 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1302) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1302Mark01, checkedPart2Row1302Mark02, checkedPart2Row1302Mark03, checkedPart2Row1302Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1302

theorem checkedPart2Row1303Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1303 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1303 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1303Mark00]; decide +kernel

theorem checkedPart2Row1303Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1303 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1303 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1303Mark01]; decide +kernel

theorem checkedPart2Row1303Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1303 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1303 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1303Mark02]; decide +kernel

theorem checkedPart2Row1303Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1303 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1303 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1303Mark03]; decide +kernel

theorem checkedPart2Row1303Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1303 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1303 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1303Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1303 : indexedFinalGate seedPart2Row1303 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1303) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1303Mark00, checkedPart2Row1303Mark01, checkedPart2Row1303Mark02, checkedPart2Row1303Mark03, checkedPart2Row1303Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1303

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
