module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1064To1072
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1064Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1064 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1064 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1064Mark00]; decide +kernel

theorem checkedPart2Row1064Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1064 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1064 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1064Mark01]; decide +kernel

theorem checkedPart2Row1064Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1064 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1064 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1064Mark02]; decide +kernel

theorem checkedPart2Row1064Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1064 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1064 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1064Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1064 : indexedFinalGate seedPart2Row1064 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1064) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1064Mark00, checkedPart2Row1064Mark01, checkedPart2Row1064Mark02, checkedPart2Row1064Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1064

theorem checkedPart2Row1065Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1065 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1065 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1065Mark01]; decide +kernel

theorem checkedPart2Row1065Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1065 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1065 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1065Mark02]; decide +kernel

theorem checkedPart2Row1065Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1065 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1065 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1065Mark03]; decide +kernel

theorem checkedPart2Row1065Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1065 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1065 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1065Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1065 : indexedFinalGate seedPart2Row1065 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1065) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1065Mark01, checkedPart2Row1065Mark02, checkedPart2Row1065Mark03, checkedPart2Row1065Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1065

theorem checkedPart2Row1066Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1066 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1066 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1066Mark00]; decide +kernel

theorem checkedPart2Row1066Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1066 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1066 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1066Mark01]; decide +kernel

theorem checkedPart2Row1066Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1066 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1066 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1066Mark02]; decide +kernel

theorem checkedPart2Row1066Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1066 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1066 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1066Mark03]; decide +kernel

theorem checkedPart2Row1066Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1066 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1066 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1066Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1066 : indexedFinalGate seedPart2Row1066 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1066) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1066Mark00, checkedPart2Row1066Mark01, checkedPart2Row1066Mark02, checkedPart2Row1066Mark03, checkedPart2Row1066Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1066

theorem checkedPart2Row1067Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1067 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1067 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1067Mark00]; decide +kernel

theorem checkedPart2Row1067Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1067 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1067 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1067Mark01]; decide +kernel

theorem checkedPart2Row1067Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1067 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1067 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1067Mark02]; decide +kernel

theorem checkedPart2Row1067Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1067 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1067 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1067Mark03]; decide +kernel

theorem checkedPart2Row1067Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1067 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1067 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1067Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1067 : indexedFinalGate seedPart2Row1067 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1067) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1067Mark00, checkedPart2Row1067Mark01, checkedPart2Row1067Mark02, checkedPart2Row1067Mark03, checkedPart2Row1067Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1067

theorem checkedPart2Row1068Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1068 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1068 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1068Mark01]; decide +kernel

theorem checkedPart2Row1068Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1068 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1068 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1068Mark02]; decide +kernel

theorem checkedPart2Row1068Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1068 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1068 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1068Mark03]; decide +kernel

theorem checkedPart2Row1068Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1068 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1068 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1068Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1068 : indexedFinalGate seedPart2Row1068 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1068) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1068Mark01, checkedPart2Row1068Mark02, checkedPart2Row1068Mark03, checkedPart2Row1068Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1068

theorem checkedPart2Row1069Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1069 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1069 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1069Mark00]; decide +kernel

theorem checkedPart2Row1069Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1069 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1069 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1069Mark01]; decide +kernel

theorem checkedPart2Row1069Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1069 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1069 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1069Mark02]; decide +kernel

theorem checkedPart2Row1069Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1069 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1069 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1069Mark03]; decide +kernel

theorem checkedPart2Row1069Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1069 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1069 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1069Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1069 : indexedFinalGate seedPart2Row1069 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1069) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1069Mark00, checkedPart2Row1069Mark01, checkedPart2Row1069Mark02, checkedPart2Row1069Mark03, checkedPart2Row1069Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1069

theorem checkedPart2Row1070Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1070 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1070 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1070Mark00]; decide +kernel

theorem checkedPart2Row1070Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1070 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1070 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1070Mark01]; decide +kernel

theorem checkedPart2Row1070Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1070 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1070 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1070Mark02]; decide +kernel

theorem checkedPart2Row1070Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1070 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1070 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1070Mark03]; decide +kernel

theorem checkedPart2Row1070Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1070 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1070 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1070Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1070 : indexedFinalGate seedPart2Row1070 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1070) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1070Mark00, checkedPart2Row1070Mark01, checkedPart2Row1070Mark02, checkedPart2Row1070Mark03, checkedPart2Row1070Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1070

theorem checkedPart2Row1071Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1071 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1071 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1071Mark00]; decide +kernel

theorem checkedPart2Row1071Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1071 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1071 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1071Mark01]; decide +kernel

theorem checkedPart2Row1071Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1071 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1071 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1071Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1071 : indexedFinalGate seedPart2Row1071 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1071) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1071Mark00, checkedPart2Row1071Mark01, checkedPart2Row1071Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1071

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
