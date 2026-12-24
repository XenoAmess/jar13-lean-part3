module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1032To1040
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1032Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1032 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1032 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1032Mark01]; decide +kernel

theorem checkedPart2Row1032Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1032 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1032 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1032Mark02]; decide +kernel

theorem checkedPart2Row1032Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1032 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1032 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1032Mark03]; decide +kernel

theorem checkedPart2Row1032Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1032 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1032 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1032Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1032 : indexedFinalGate seedPart2Row1032 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1032) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1032Mark01, checkedPart2Row1032Mark02, checkedPart2Row1032Mark03, checkedPart2Row1032Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1032

theorem checkedPart2Row1033Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1033 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1033 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1033Mark00]; decide +kernel

theorem checkedPart2Row1033Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1033 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1033 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1033Mark01]; decide +kernel

theorem checkedPart2Row1033Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1033 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1033 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1033Mark02]; decide +kernel

theorem checkedPart2Row1033Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1033 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1033 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1033Mark03]; decide +kernel

theorem checkedPart2Row1033Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1033 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1033 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1033Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1033 : indexedFinalGate seedPart2Row1033 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1033) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1033Mark00, checkedPart2Row1033Mark01, checkedPart2Row1033Mark02, checkedPart2Row1033Mark03, checkedPart2Row1033Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1033

theorem checkedPart2Row1034Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1034 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1034 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1034Mark01]; decide +kernel

theorem checkedPart2Row1034Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1034 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1034 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1034Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1034 : indexedFinalGate seedPart2Row1034 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1034) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1034Mark01, checkedPart2Row1034Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1034

theorem checkedPart2Row1035Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1035 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1035 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1035Mark00]; decide +kernel

theorem checkedPart2Row1035Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1035 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1035 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1035Mark01]; decide +kernel

theorem checkedPart2Row1035Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1035 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1035 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1035Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1035 : indexedFinalGate seedPart2Row1035 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1035) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1035Mark00, checkedPart2Row1035Mark01, checkedPart2Row1035Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1035

theorem checkedPart2Row1036Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1036 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1036 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1036Mark00]; decide +kernel

theorem checkedPart2Row1036Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1036 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1036 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1036Mark01]; decide +kernel

theorem checkedPart2Row1036Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1036 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1036 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1036Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1036 : indexedFinalGate seedPart2Row1036 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1036) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1036Mark00, checkedPart2Row1036Mark01, checkedPart2Row1036Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1036

theorem checkedPart2Row1037Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1037 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1037 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1037Mark00]; decide +kernel

theorem checkedPart2Row1037Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1037 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1037 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1037Mark01]; decide +kernel

theorem checkedPart2Row1037Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1037 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1037 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1037Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1037 : indexedFinalGate seedPart2Row1037 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1037) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1037Mark00, checkedPart2Row1037Mark01, checkedPart2Row1037Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1037

theorem checkedPart2Row1038Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1038 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1038 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1038Mark00]; decide +kernel

theorem checkedPart2Row1038Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1038 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1038 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1038Mark01]; decide +kernel

theorem checkedPart2Row1038Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1038 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1038 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1038Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1038 : indexedFinalGate seedPart2Row1038 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1038) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1038Mark00, checkedPart2Row1038Mark01, checkedPart2Row1038Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1038

theorem checkedPart2Row1039Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1039 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1039 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1039Mark01]; decide +kernel

theorem checkedPart2Row1039Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1039 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1039 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1039Mark02]; decide +kernel

theorem checkedPart2Row1039Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1039 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1039 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1039Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1039 : indexedFinalGate seedPart2Row1039 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1039) =
      ([1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1039Mark01, checkedPart2Row1039Mark02, checkedPart2Row1039Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1039

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
