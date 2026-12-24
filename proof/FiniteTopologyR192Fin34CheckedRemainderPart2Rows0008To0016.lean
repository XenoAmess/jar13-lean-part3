module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0008To0016
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0008Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0008 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0008 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0008Mark00]; decide +kernel

theorem checkedPart2Row0008Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0008 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0008 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0008Mark01]; decide +kernel

theorem checkedPart2Row0008Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0008 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0008 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0008Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0008 : indexedFinalGate seedPart2Row0008 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0008) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0008Mark00, checkedPart2Row0008Mark01, checkedPart2Row0008Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0008

theorem checkedPart2Row0009Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0009 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0009 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0009Mark00]; decide +kernel

theorem checkedPart2Row0009Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0009 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0009 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0009Mark01]; decide +kernel

theorem checkedPart2Row0009Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0009 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0009 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0009Mark02]; decide +kernel

theorem checkedPart2Row0009Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0009 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0009 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0009Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0009 : indexedFinalGate seedPart2Row0009 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0009) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0009Mark00, checkedPart2Row0009Mark01, checkedPart2Row0009Mark02, checkedPart2Row0009Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0009

theorem checkedPart2Row0010Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0010 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0010 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0010Mark00]; decide +kernel

theorem checkedPart2Row0010Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0010 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0010 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0010Mark01]; decide +kernel

theorem checkedPart2Row0010Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0010 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0010 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0010Mark02]; decide +kernel

theorem checkedPart2Row0010Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0010 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0010 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0010Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0010 : indexedFinalGate seedPart2Row0010 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0010) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0010Mark00, checkedPart2Row0010Mark01, checkedPart2Row0010Mark02, checkedPart2Row0010Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0010

theorem checkedPart2Row0011Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0011 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0011 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0011Mark00]; decide +kernel

theorem checkedPart2Row0011Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0011 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0011 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0011Mark01]; decide +kernel

theorem checkedPart2Row0011Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0011 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0011 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0011Mark02]; decide +kernel

theorem checkedPart2Row0011Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0011 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0011 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0011Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0011 : indexedFinalGate seedPart2Row0011 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0011) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0011Mark00, checkedPart2Row0011Mark01, checkedPart2Row0011Mark02, checkedPart2Row0011Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0011

theorem checkedPart2Row0012Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0012 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0012 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0012Mark00]; decide +kernel

theorem checkedPart2Row0012Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0012 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0012 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0012Mark01]; decide +kernel

theorem checkedPart2Row0012Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0012 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0012 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0012Mark02]; decide +kernel

theorem checkedPart2Row0012Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0012 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0012 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0012Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0012 : indexedFinalGate seedPart2Row0012 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0012) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0012Mark00, checkedPart2Row0012Mark01, checkedPart2Row0012Mark02, checkedPart2Row0012Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0012

theorem checkedPart2Row0013Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0013 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0013 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0013Mark00]; decide +kernel

theorem checkedPart2Row0013Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0013 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0013 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0013Mark01]; decide +kernel

theorem checkedPart2Row0013Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0013 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0013 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0013Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0013 : indexedFinalGate seedPart2Row0013 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0013) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0013Mark00, checkedPart2Row0013Mark01, checkedPart2Row0013Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0013

theorem checkedPart2Row0014Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0014 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0014 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0014Mark00]; decide +kernel

theorem checkedPart2Row0014Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0014 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0014 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0014Mark01]; decide +kernel

theorem checkedPart2Row0014Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0014 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0014 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0014Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0014 : indexedFinalGate seedPart2Row0014 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0014) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0014Mark00, checkedPart2Row0014Mark01, checkedPart2Row0014Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0014

theorem checkedPart2Row0015Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0015 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0015 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0015Mark00]; decide +kernel

theorem checkedPart2Row0015Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0015 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0015 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0015Mark01]; decide +kernel

theorem checkedPart2Row0015Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0015 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0015 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0015Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0015 : indexedFinalGate seedPart2Row0015 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0015) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0015Mark00, checkedPart2Row0015Mark01, checkedPart2Row0015Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0015

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
