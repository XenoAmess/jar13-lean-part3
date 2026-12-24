module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1008To1016
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1008Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1008 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1008 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1008Mark00]; decide +kernel

theorem checkedPart2Row1008Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1008 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1008 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1008Mark01]; decide +kernel

theorem checkedPart2Row1008Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1008 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1008 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1008Mark02]; decide +kernel

theorem checkedPart2Row1008Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1008 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1008 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1008Mark03]; decide +kernel

theorem checkedPart2Row1008Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1008 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1008 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1008Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1008 : indexedFinalGate seedPart2Row1008 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1008) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1008Mark00, checkedPart2Row1008Mark01, checkedPart2Row1008Mark02, checkedPart2Row1008Mark03, checkedPart2Row1008Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1008

theorem checkedPart2Row1009Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1009 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1009 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1009Mark00]; decide +kernel

theorem checkedPart2Row1009Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1009 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1009 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1009Mark01]; decide +kernel

theorem checkedPart2Row1009Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1009 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1009 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1009Mark02]; decide +kernel

theorem checkedPart2Row1009Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1009 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1009 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1009Mark03]; decide +kernel

theorem checkedPart2Row1009Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1009 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1009 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1009Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1009 : indexedFinalGate seedPart2Row1009 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1009) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1009Mark00, checkedPart2Row1009Mark01, checkedPart2Row1009Mark02, checkedPart2Row1009Mark03, checkedPart2Row1009Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1009

theorem checkedPart2Row1010Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1010 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1010 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1010Mark00]; decide +kernel

theorem checkedPart2Row1010Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1010 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1010 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1010Mark01]; decide +kernel

theorem checkedPart2Row1010Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1010 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1010 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1010Mark02]; decide +kernel

theorem checkedPart2Row1010Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1010 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1010 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1010Mark03]; decide +kernel

theorem checkedPart2Row1010Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1010 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1010 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1010Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1010 : indexedFinalGate seedPart2Row1010 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1010) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1010Mark00, checkedPart2Row1010Mark01, checkedPart2Row1010Mark02, checkedPart2Row1010Mark03, checkedPart2Row1010Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1010

theorem checkedPart2Row1011Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1011 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1011 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1011Mark01]; decide +kernel

theorem checkedPart2Row1011Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1011 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1011 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1011Mark02]; decide +kernel

theorem checkedPart2Row1011Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1011 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1011 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1011Mark03]; decide +kernel

theorem checkedPart2Row1011Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1011 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1011 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1011Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1011 : indexedFinalGate seedPart2Row1011 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1011) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1011Mark01, checkedPart2Row1011Mark02, checkedPart2Row1011Mark03, checkedPart2Row1011Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1011

theorem checkedPart2Row1012Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1012 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1012 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1012Mark00]; decide +kernel

theorem checkedPart2Row1012Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1012 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1012 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1012Mark01]; decide +kernel

theorem checkedPart2Row1012Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1012 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1012 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1012Mark02]; decide +kernel

theorem checkedPart2Row1012Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1012 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1012 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1012Mark03]; decide +kernel

theorem checkedPart2Row1012Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1012 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1012 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1012Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1012 : indexedFinalGate seedPart2Row1012 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1012) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1012Mark00, checkedPart2Row1012Mark01, checkedPart2Row1012Mark02, checkedPart2Row1012Mark03, checkedPart2Row1012Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1012

theorem checkedPart2Row1013Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1013 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1013 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1013Mark00]; decide +kernel

theorem checkedPart2Row1013Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1013 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1013 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1013Mark01]; decide +kernel

theorem checkedPart2Row1013Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1013 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1013 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1013Mark02]; decide +kernel

theorem checkedPart2Row1013Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1013 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1013 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1013Mark03]; decide +kernel

theorem checkedPart2Row1013Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1013 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1013 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1013Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1013 : indexedFinalGate seedPart2Row1013 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1013) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1013Mark00, checkedPart2Row1013Mark01, checkedPart2Row1013Mark02, checkedPart2Row1013Mark03, checkedPart2Row1013Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1013

theorem checkedPart2Row1014Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1014 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1014 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1014Mark00]; decide +kernel

theorem checkedPart2Row1014Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1014 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1014 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1014Mark01]; decide +kernel

theorem checkedPart2Row1014Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1014 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1014 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1014Mark02]; decide +kernel

theorem checkedPart2Row1014Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1014 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1014 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1014Mark03]; decide +kernel

theorem checkedPart2Row1014Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1014 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1014 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1014Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1014 : indexedFinalGate seedPart2Row1014 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1014) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1014Mark00, checkedPart2Row1014Mark01, checkedPart2Row1014Mark02, checkedPart2Row1014Mark03, checkedPart2Row1014Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1014

theorem checkedPart2Row1015Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1015 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1015 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1015Mark00]; decide +kernel

theorem checkedPart2Row1015Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1015 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1015 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1015Mark01]; decide +kernel

theorem checkedPart2Row1015Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1015 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1015 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1015Mark02]; decide +kernel

theorem checkedPart2Row1015Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1015 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1015 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1015Mark03]; decide +kernel

theorem checkedPart2Row1015Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1015 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1015 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1015Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1015 : indexedFinalGate seedPart2Row1015 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1015) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1015Mark00, checkedPart2Row1015Mark01, checkedPart2Row1015Mark02, checkedPart2Row1015Mark03, checkedPart2Row1015Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1015

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
