module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1000To1008
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1000Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1000 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1000 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1000Mark00]; decide +kernel

theorem checkedPart2Row1000Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1000 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1000 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1000Mark01]; decide +kernel

theorem checkedPart2Row1000Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1000 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1000 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1000Mark02]; decide +kernel

theorem checkedPart2Row1000Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1000 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1000 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1000Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1000 : indexedFinalGate seedPart2Row1000 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1000) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1000Mark00, checkedPart2Row1000Mark01, checkedPart2Row1000Mark02, checkedPart2Row1000Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1000

theorem checkedPart2Row1001Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1001 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1001 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1001Mark00]; decide +kernel

theorem checkedPart2Row1001Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1001 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1001 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1001Mark01]; decide +kernel

theorem checkedPart2Row1001Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1001 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1001 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1001Mark02]; decide +kernel

theorem checkedPart2Row1001Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1001 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1001 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1001Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1001 : indexedFinalGate seedPart2Row1001 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1001) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1001Mark00, checkedPart2Row1001Mark01, checkedPart2Row1001Mark02, checkedPart2Row1001Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1001

theorem checkedPart2Row1002Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1002 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1002 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1002Mark00]; decide +kernel

theorem checkedPart2Row1002Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1002 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1002 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1002Mark01]; decide +kernel

theorem checkedPart2Row1002Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1002 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1002 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1002Mark02]; decide +kernel

theorem checkedPart2Row1002Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1002 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1002 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1002Mark03]; decide +kernel

theorem checkedPart2Row1002Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1002 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1002 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1002Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1002 : indexedFinalGate seedPart2Row1002 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1002) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1002Mark00, checkedPart2Row1002Mark01, checkedPart2Row1002Mark02, checkedPart2Row1002Mark03, checkedPart2Row1002Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1002

theorem checkedPart2Row1003Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1003 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1003 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1003Mark00]; decide +kernel

theorem checkedPart2Row1003Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1003 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1003 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1003Mark01]; decide +kernel

theorem checkedPart2Row1003Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1003 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1003 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1003Mark02]; decide +kernel

theorem checkedPart2Row1003Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1003 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1003 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1003Mark03]; decide +kernel

theorem checkedPart2Row1003Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1003 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1003 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1003Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1003 : indexedFinalGate seedPart2Row1003 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1003) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1003Mark00, checkedPart2Row1003Mark01, checkedPart2Row1003Mark02, checkedPart2Row1003Mark03, checkedPart2Row1003Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1003

theorem checkedPart2Row1004Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1004 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1004 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1004Mark00]; decide +kernel

theorem checkedPart2Row1004Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1004 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1004 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1004Mark01]; decide +kernel

theorem checkedPart2Row1004Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1004 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1004 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1004Mark02]; decide +kernel

theorem checkedPart2Row1004Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1004 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1004 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1004Mark03]; decide +kernel

theorem checkedPart2Row1004Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1004 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1004 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1004Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1004 : indexedFinalGate seedPart2Row1004 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1004) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1004Mark00, checkedPart2Row1004Mark01, checkedPart2Row1004Mark02, checkedPart2Row1004Mark03, checkedPart2Row1004Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1004

theorem checkedPart2Row1005Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1005 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1005 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1005Mark00]; decide +kernel

theorem checkedPart2Row1005Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1005 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1005 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1005Mark01]; decide +kernel

theorem checkedPart2Row1005Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1005 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1005 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1005Mark02]; decide +kernel

theorem checkedPart2Row1005Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1005 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1005 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1005Mark03]; decide +kernel

theorem checkedPart2Row1005Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1005 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1005 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1005Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1005 : indexedFinalGate seedPart2Row1005 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1005) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1005Mark00, checkedPart2Row1005Mark01, checkedPart2Row1005Mark02, checkedPart2Row1005Mark03, checkedPart2Row1005Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1005

theorem checkedPart2Row1006Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1006 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1006 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1006Mark00]; decide +kernel

theorem checkedPart2Row1006Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1006 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1006 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1006Mark01]; decide +kernel

theorem checkedPart2Row1006Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1006 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1006 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1006Mark02]; decide +kernel

theorem checkedPart2Row1006Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1006 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1006 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1006Mark03]; decide +kernel

theorem checkedPart2Row1006Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1006 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1006 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1006Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1006 : indexedFinalGate seedPart2Row1006 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1006) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1006Mark00, checkedPart2Row1006Mark01, checkedPart2Row1006Mark02, checkedPart2Row1006Mark03, checkedPart2Row1006Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1006

theorem checkedPart2Row1007Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1007 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1007 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1007Mark00]; decide +kernel

theorem checkedPart2Row1007Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1007 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1007 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1007Mark01]; decide +kernel

theorem checkedPart2Row1007Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1007 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1007 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1007Mark02]; decide +kernel

theorem checkedPart2Row1007Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1007 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1007 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1007Mark03]; decide +kernel

theorem checkedPart2Row1007Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1007 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1007 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1007Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1007 : indexedFinalGate seedPart2Row1007 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1007) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1007Mark00, checkedPart2Row1007Mark01, checkedPart2Row1007Mark02, checkedPart2Row1007Mark03, checkedPart2Row1007Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1007

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
