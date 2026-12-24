module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0000To0008
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0000Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0000 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0000 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0000Mark00]; decide +kernel

theorem checkedPart2Row0000Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0000 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0000 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0000Mark01]; decide +kernel

theorem checkedPart2Row0000Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0000 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0000 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0000Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0000 : indexedFinalGate seedPart2Row0000 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0000) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0000Mark00, checkedPart2Row0000Mark01, checkedPart2Row0000Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0000

theorem checkedPart2Row0001Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0001 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0001 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0001Mark00]; decide +kernel

theorem checkedPart2Row0001Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0001 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0001 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0001Mark01]; decide +kernel

theorem checkedPart2Row0001Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0001 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0001 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0001Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0001 : indexedFinalGate seedPart2Row0001 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0001) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0001Mark00, checkedPart2Row0001Mark01, checkedPart2Row0001Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0001

theorem checkedPart2Row0002Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0002 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0002 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0002Mark00]; decide +kernel

theorem checkedPart2Row0002Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0002 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0002 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0002Mark01]; decide +kernel

theorem checkedPart2Row0002Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0002 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0002 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0002Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0002 : indexedFinalGate seedPart2Row0002 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0002) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0002Mark00, checkedPart2Row0002Mark01, checkedPart2Row0002Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0002

theorem checkedPart2Row0003Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0003 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0003 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0003Mark00]; decide +kernel

theorem checkedPart2Row0003Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0003 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0003 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0003Mark01]; decide +kernel

theorem checkedPart2Row0003Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0003 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0003 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0003Mark02]; decide +kernel

theorem checkedPart2Row0003Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0003 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0003 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0003Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0003 : indexedFinalGate seedPart2Row0003 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0003) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0003Mark00, checkedPart2Row0003Mark01, checkedPart2Row0003Mark02, checkedPart2Row0003Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0003

theorem checkedPart2Row0004Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0004 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0004 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0004Mark00]; decide +kernel

theorem checkedPart2Row0004Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0004 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0004 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0004Mark01]; decide +kernel

theorem checkedPart2Row0004Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0004 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0004 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0004Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0004 : indexedFinalGate seedPart2Row0004 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0004) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0004Mark00, checkedPart2Row0004Mark01, checkedPart2Row0004Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0004

theorem checkedPart2Row0005Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0005 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0005 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0005Mark00]; decide +kernel

theorem checkedPart2Row0005Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0005 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0005 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0005Mark01]; decide +kernel

theorem checkedPart2Row0005Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0005 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0005 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0005Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0005 : indexedFinalGate seedPart2Row0005 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0005) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0005Mark00, checkedPart2Row0005Mark01, checkedPart2Row0005Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0005

theorem checkedPart2Row0006Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0006 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0006 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0006Mark00]; decide +kernel

theorem checkedPart2Row0006Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0006 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0006 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0006Mark01]; decide +kernel

theorem checkedPart2Row0006Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0006 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0006 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0006Mark02]; decide +kernel

theorem checkedPart2Row0006Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0006 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0006 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0006Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0006 : indexedFinalGate seedPart2Row0006 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0006) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0006Mark00, checkedPart2Row0006Mark01, checkedPart2Row0006Mark02, checkedPart2Row0006Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0006

theorem checkedPart2Row0007Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0007 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0007 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0007Mark00]; decide +kernel

theorem checkedPart2Row0007Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0007 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0007 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0007Mark01]; decide +kernel

theorem checkedPart2Row0007Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0007 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0007 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0007Mark02]; decide +kernel

theorem checkedPart2Row0007Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0007 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0007 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0007Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0007 : indexedFinalGate seedPart2Row0007 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0007) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0007Mark00, checkedPart2Row0007Mark01, checkedPart2Row0007Mark02, checkedPart2Row0007Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0007

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
