module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0036To0044
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0036Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0036 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0036 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0036Mark00]; decide +kernel

theorem checkedPart1Row0036Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0036 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0036 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0036Mark01]; decide +kernel

theorem checkedPart1Row0036Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0036 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0036 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0036Mark02]; decide +kernel

theorem checkedPart1Row0036Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0036 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0036 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0036Mark03]; decide +kernel

theorem checkedPart1Row0036Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0036 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0036 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0036Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0036 : indexedFinalGate seedPart1Row0036 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0036) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0036Mark00, checkedPart1Row0036Mark01, checkedPart1Row0036Mark02, checkedPart1Row0036Mark03, checkedPart1Row0036Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0036

theorem checkedPart1Row0037Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0037 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0037 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0037Mark00]; decide +kernel

theorem checkedPart1Row0037Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0037 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0037 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0037Mark01]; decide +kernel

theorem checkedPart1Row0037Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0037 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0037 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0037Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0037 : indexedFinalGate seedPart1Row0037 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0037) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0037Mark00, checkedPart1Row0037Mark01, checkedPart1Row0037Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0037

theorem checkedPart1Row0038Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0038 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0038 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0038Mark00]; decide +kernel

theorem checkedPart1Row0038Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0038 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0038 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0038Mark01]; decide +kernel

theorem checkedPart1Row0038Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0038 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0038 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0038Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0038 : indexedFinalGate seedPart1Row0038 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0038) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0038Mark00, checkedPart1Row0038Mark01, checkedPart1Row0038Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0038

theorem checkedPart1Row0039Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0039 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0039 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0039Mark00]; decide +kernel

theorem checkedPart1Row0039Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0039 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0039 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0039Mark01]; decide +kernel

theorem checkedPart1Row0039Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0039 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0039 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0039Mark02]; decide +kernel

theorem checkedPart1Row0039Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0039 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0039 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0039Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0039 : indexedFinalGate seedPart1Row0039 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0039) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0039Mark00, checkedPart1Row0039Mark01, checkedPart1Row0039Mark02, checkedPart1Row0039Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0039

theorem checkedPart1Row0040Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0040 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0040 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0040Mark00]; decide +kernel

theorem checkedPart1Row0040Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0040 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0040 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0040Mark01]; decide +kernel

theorem checkedPart1Row0040Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0040 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0040 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0040Mark02]; decide +kernel

theorem checkedPart1Row0040Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0040 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0040 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0040Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0040 : indexedFinalGate seedPart1Row0040 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0040) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0040Mark00, checkedPart1Row0040Mark01, checkedPart1Row0040Mark02, checkedPart1Row0040Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0040

theorem checkedPart1Row0041Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0041 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0041 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0041Mark00]; decide +kernel

theorem checkedPart1Row0041Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0041 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0041 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0041Mark01]; decide +kernel

theorem checkedPart1Row0041Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0041 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0041 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0041Mark02]; decide +kernel

theorem checkedPart1Row0041Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0041 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0041 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0041Mark03]; decide +kernel

theorem checkedPart1Row0041Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0041 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0041 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0041Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0041 : indexedFinalGate seedPart1Row0041 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0041) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0041Mark00, checkedPart1Row0041Mark01, checkedPart1Row0041Mark02, checkedPart1Row0041Mark03, checkedPart1Row0041Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0041

theorem checkedPart1Row0042Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0042 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0042 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0042Mark00]; decide +kernel

theorem checkedPart1Row0042Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0042 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0042 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0042Mark01]; decide +kernel

theorem checkedPart1Row0042Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0042 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0042 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0042Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0042 : indexedFinalGate seedPart1Row0042 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0042) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0042Mark00, checkedPart1Row0042Mark01, checkedPart1Row0042Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0042

theorem checkedPart1Row0043Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0043 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0043 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0043Mark00]; decide +kernel

theorem checkedPart1Row0043Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0043 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0043 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0043Mark01]; decide +kernel

theorem checkedPart1Row0043Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0043 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0043 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0043Mark02]; decide +kernel

theorem checkedPart1Row0043Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0043 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0043 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0043Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0043 : indexedFinalGate seedPart1Row0043 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0043) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0043Mark00, checkedPart1Row0043Mark01, checkedPart1Row0043Mark02, checkedPart1Row0043Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0043

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
