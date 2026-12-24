module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0012To0020
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0012Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0012 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0012 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0012Mark00]; decide +kernel

theorem checkedPart1Row0012Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0012 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0012 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0012Mark01]; decide +kernel

theorem checkedPart1Row0012Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0012 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0012 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0012Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0012 : indexedFinalGate seedPart1Row0012 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0012) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0012Mark00, checkedPart1Row0012Mark01, checkedPart1Row0012Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0012

theorem checkedPart1Row0013Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0013 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0013 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0013Mark00]; decide +kernel

theorem checkedPart1Row0013Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0013 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0013 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0013Mark01]; decide +kernel

theorem checkedPart1Row0013Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0013 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0013 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0013Mark02]; decide +kernel

theorem checkedPart1Row0013Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0013 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0013 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0013Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0013 : indexedFinalGate seedPart1Row0013 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0013) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0013Mark00, checkedPart1Row0013Mark01, checkedPart1Row0013Mark02, checkedPart1Row0013Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0013

theorem checkedPart1Row0014Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0014 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0014 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0014Mark00]; decide +kernel

theorem checkedPart1Row0014Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0014 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0014 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0014Mark01]; decide +kernel

theorem checkedPart1Row0014Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0014 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0014 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0014Mark02]; decide +kernel

theorem checkedPart1Row0014Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0014 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0014 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0014Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0014 : indexedFinalGate seedPart1Row0014 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0014) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0014Mark00, checkedPart1Row0014Mark01, checkedPart1Row0014Mark02, checkedPart1Row0014Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0014

theorem checkedPart1Row0015Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0015 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0015 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0015Mark00]; decide +kernel

theorem checkedPart1Row0015Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0015 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0015 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0015Mark01]; decide +kernel

theorem checkedPart1Row0015Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0015 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0015 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0015Mark02]; decide +kernel

theorem checkedPart1Row0015Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0015 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0015 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0015Mark03]; decide +kernel

theorem checkedPart1Row0015Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0015 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0015 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0015Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0015 : indexedFinalGate seedPart1Row0015 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0015) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0015Mark00, checkedPart1Row0015Mark01, checkedPart1Row0015Mark02, checkedPart1Row0015Mark03, checkedPart1Row0015Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0015

theorem checkedPart1Row0016Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0016 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0016 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0016Mark00]; decide +kernel

theorem checkedPart1Row0016Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0016 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0016 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0016Mark01]; decide +kernel

theorem checkedPart1Row0016Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0016 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0016 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0016Mark02]; decide +kernel

theorem checkedPart1Row0016Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0016 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0016 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0016Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0016 : indexedFinalGate seedPart1Row0016 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0016) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0016Mark00, checkedPart1Row0016Mark01, checkedPart1Row0016Mark02, checkedPart1Row0016Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0016

theorem checkedPart1Row0017Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0017 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0017 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0017Mark01]; decide +kernel

theorem checkedPart1Row0017Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0017 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0017 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0017Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0017 : indexedFinalGate seedPart1Row0017 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0017) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0017Mark01, checkedPart1Row0017Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0017

theorem checkedPart1Row0018Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0018 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0018 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0018Mark00]; decide +kernel

theorem checkedPart1Row0018Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0018 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0018 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0018Mark01]; decide +kernel

theorem checkedPart1Row0018Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0018 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0018 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0018Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0018 : indexedFinalGate seedPart1Row0018 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0018) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0018Mark00, checkedPart1Row0018Mark01, checkedPart1Row0018Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0018

theorem checkedPart1Row0019Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0019 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0019 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0019Mark00]; decide +kernel

theorem checkedPart1Row0019Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0019 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0019 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0019Mark01]; decide +kernel

theorem checkedPart1Row0019Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0019 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0019 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0019Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0019 : indexedFinalGate seedPart1Row0019 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0019) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0019Mark00, checkedPart1Row0019Mark01, checkedPart1Row0019Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0019

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
