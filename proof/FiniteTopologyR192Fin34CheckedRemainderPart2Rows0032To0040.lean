module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0032To0040
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0032Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0032 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0032 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0032Mark00]; decide +kernel

theorem checkedPart2Row0032Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0032 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0032 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0032Mark01]; decide +kernel

theorem checkedPart2Row0032Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0032 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0032 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0032Mark02]; decide +kernel

theorem checkedPart2Row0032Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0032 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0032 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0032Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0032 : indexedFinalGate seedPart2Row0032 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0032) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0032Mark00, checkedPart2Row0032Mark01, checkedPart2Row0032Mark02, checkedPart2Row0032Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0032

theorem checkedPart2Row0033Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0033 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0033 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0033Mark00]; decide +kernel

theorem checkedPart2Row0033Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0033 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0033 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0033Mark01]; decide +kernel

theorem checkedPart2Row0033Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0033 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0033 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0033Mark02]; decide +kernel

theorem checkedPart2Row0033Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0033 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0033 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0033Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0033 : indexedFinalGate seedPart2Row0033 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0033) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0033Mark00, checkedPart2Row0033Mark01, checkedPart2Row0033Mark02, checkedPart2Row0033Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0033

theorem checkedPart2Row0034Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0034 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0034 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0034Mark00]; decide +kernel

theorem checkedPart2Row0034Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0034 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0034 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0034Mark01]; decide +kernel

theorem checkedPart2Row0034Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0034 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0034 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0034Mark02]; decide +kernel

theorem checkedPart2Row0034Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0034 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0034 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0034Mark03]; decide +kernel

theorem checkedPart2Row0034Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0034 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0034 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0034Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0034 : indexedFinalGate seedPart2Row0034 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0034) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0034Mark00, checkedPart2Row0034Mark01, checkedPart2Row0034Mark02, checkedPart2Row0034Mark03, checkedPart2Row0034Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0034

theorem checkedPart2Row0035Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0035 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0035 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0035Mark00]; decide +kernel

theorem checkedPart2Row0035Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0035 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0035 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0035Mark01]; decide +kernel

theorem checkedPart2Row0035Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0035 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0035 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0035Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0035 : indexedFinalGate seedPart2Row0035 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0035) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0035Mark00, checkedPart2Row0035Mark01, checkedPart2Row0035Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0035

theorem checkedPart2Row0036Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0036 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0036 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0036Mark00]; decide +kernel

theorem checkedPart2Row0036Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0036 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0036 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0036Mark01]; decide +kernel

theorem checkedPart2Row0036Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0036 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0036 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0036Mark02]; decide +kernel

theorem checkedPart2Row0036Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0036 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0036 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0036Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0036 : indexedFinalGate seedPart2Row0036 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0036) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0036Mark00, checkedPart2Row0036Mark01, checkedPart2Row0036Mark02, checkedPart2Row0036Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0036

theorem checkedPart2Row0037Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0037 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0037 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0037Mark00]; decide +kernel

theorem checkedPart2Row0037Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0037 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0037 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0037Mark01]; decide +kernel

theorem checkedPart2Row0037Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0037 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0037 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0037Mark02]; decide +kernel

theorem checkedPart2Row0037Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0037 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0037 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0037Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0037 : indexedFinalGate seedPart2Row0037 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0037) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0037Mark00, checkedPart2Row0037Mark01, checkedPart2Row0037Mark02, checkedPart2Row0037Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0037

theorem checkedPart2Row0038Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0038 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0038 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0038Mark00]; decide +kernel

theorem checkedPart2Row0038Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0038 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0038 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0038Mark01]; decide +kernel

theorem checkedPart2Row0038Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0038 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0038 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0038Mark02]; decide +kernel

theorem checkedPart2Row0038Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0038 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0038 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0038Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0038 : indexedFinalGate seedPart2Row0038 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0038) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0038Mark00, checkedPart2Row0038Mark01, checkedPart2Row0038Mark02, checkedPart2Row0038Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0038

theorem checkedPart2Row0039Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0039 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0039 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0039Mark00]; decide +kernel

theorem checkedPart2Row0039Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0039 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0039 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0039Mark01]; decide +kernel

theorem checkedPart2Row0039Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0039 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0039 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0039Mark02]; decide +kernel

theorem checkedPart2Row0039Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0039 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0039 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0039Mark03]; decide +kernel

theorem checkedPart2Row0039Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0039 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0039 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0039Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0039 : indexedFinalGate seedPart2Row0039 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0039) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0039Mark00, checkedPart2Row0039Mark01, checkedPart2Row0039Mark02, checkedPart2Row0039Mark03, checkedPart2Row0039Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0039

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
