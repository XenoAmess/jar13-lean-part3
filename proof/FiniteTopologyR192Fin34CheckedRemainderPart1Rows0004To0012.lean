module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0004To0012
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0004Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0004 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0004 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0004Mark00]; decide +kernel

theorem checkedPart1Row0004Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0004 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0004 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0004Mark01]; decide +kernel

theorem checkedPart1Row0004Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0004 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0004 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0004Mark02]; decide +kernel

theorem checkedPart1Row0004Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0004 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0004 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0004Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0004 : indexedFinalGate seedPart1Row0004 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0004) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0004Mark00, checkedPart1Row0004Mark01, checkedPart1Row0004Mark02, checkedPart1Row0004Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0004

theorem checkedPart1Row0005Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0005 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0005 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0005Mark00]; decide +kernel

theorem checkedPart1Row0005Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0005 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0005 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0005Mark01]; decide +kernel

theorem checkedPart1Row0005Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0005 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0005 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0005Mark02]; decide +kernel

theorem checkedPart1Row0005Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0005 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0005 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0005Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0005 : indexedFinalGate seedPart1Row0005 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0005) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0005Mark00, checkedPart1Row0005Mark01, checkedPart1Row0005Mark02, checkedPart1Row0005Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0005

theorem checkedPart1Row0006Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0006 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0006 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0006Mark00]; decide +kernel

theorem checkedPart1Row0006Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0006 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0006 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0006Mark01]; decide +kernel

theorem checkedPart1Row0006Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0006 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0006 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0006Mark02]; decide +kernel

theorem checkedPart1Row0006Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0006 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0006 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0006Mark03]; decide +kernel

theorem checkedPart1Row0006Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0006 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0006 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0006Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0006 : indexedFinalGate seedPart1Row0006 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0006) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0006Mark00, checkedPart1Row0006Mark01, checkedPart1Row0006Mark02, checkedPart1Row0006Mark03, checkedPart1Row0006Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0006

theorem checkedPart1Row0007Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0007 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0007 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0007Mark00]; decide +kernel

theorem checkedPart1Row0007Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0007 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0007 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0007Mark01]; decide +kernel

theorem checkedPart1Row0007Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0007 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0007 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0007Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0007 : indexedFinalGate seedPart1Row0007 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0007) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0007Mark00, checkedPart1Row0007Mark01, checkedPart1Row0007Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0007

theorem checkedPart1Row0008Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0008 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0008 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0008Mark00]; decide +kernel

theorem checkedPart1Row0008Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0008 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0008 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0008Mark01]; decide +kernel

theorem checkedPart1Row0008Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0008 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0008 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0008Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0008 : indexedFinalGate seedPart1Row0008 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0008) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0008Mark00, checkedPart1Row0008Mark01, checkedPart1Row0008Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0008

theorem checkedPart1Row0009Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0009 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0009 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0009Mark00]; decide +kernel

theorem checkedPart1Row0009Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0009 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0009 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0009Mark01]; decide +kernel

theorem checkedPart1Row0009Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0009 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0009 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0009Mark02]; decide +kernel

theorem checkedPart1Row0009Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0009 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0009 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0009Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0009 : indexedFinalGate seedPart1Row0009 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0009) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0009Mark00, checkedPart1Row0009Mark01, checkedPart1Row0009Mark02, checkedPart1Row0009Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0009

theorem checkedPart1Row0010Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0010 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0010 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0010Mark00]; decide +kernel

theorem checkedPart1Row0010Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0010 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0010 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0010Mark01]; decide +kernel

theorem checkedPart1Row0010Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0010 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0010 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0010Mark02]; decide +kernel

theorem checkedPart1Row0010Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0010 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0010 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0010Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0010 : indexedFinalGate seedPart1Row0010 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0010) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0010Mark00, checkedPart1Row0010Mark01, checkedPart1Row0010Mark02, checkedPart1Row0010Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0010

theorem checkedPart1Row0011Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0011 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0011 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0011Mark00]; decide +kernel

theorem checkedPart1Row0011Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0011 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0011 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0011Mark01]; decide +kernel

theorem checkedPart1Row0011Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0011 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0011 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0011Mark02]; decide +kernel

theorem checkedPart1Row0011Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0011 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0011 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0011Mark03]; decide +kernel

theorem checkedPart1Row0011Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0011 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0011 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0011Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0011 : indexedFinalGate seedPart1Row0011 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0011) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0011Mark00, checkedPart1Row0011Mark01, checkedPart1Row0011Mark02, checkedPart1Row0011Mark03, checkedPart1Row0011Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0011

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
