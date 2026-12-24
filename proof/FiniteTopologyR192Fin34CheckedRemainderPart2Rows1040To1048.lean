module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1040To1048
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1040Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1040 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1040 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1040Mark00]; decide +kernel

theorem checkedPart2Row1040Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1040 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1040 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1040Mark01]; decide +kernel

theorem checkedPart2Row1040Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1040 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1040 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1040Mark02]; decide +kernel

theorem checkedPart2Row1040Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1040 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1040 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1040Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1040 : indexedFinalGate seedPart2Row1040 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1040) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1040Mark00, checkedPart2Row1040Mark01, checkedPart2Row1040Mark02, checkedPart2Row1040Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1040

theorem checkedPart2Row1041Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1041 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1041 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1041Mark00]; decide +kernel

theorem checkedPart2Row1041Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1041 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1041 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1041Mark01]; decide +kernel

theorem checkedPart2Row1041Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1041 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1041 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1041Mark02]; decide +kernel

theorem checkedPart2Row1041Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1041 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1041 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1041Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1041 : indexedFinalGate seedPart2Row1041 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1041) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1041Mark00, checkedPart2Row1041Mark01, checkedPart2Row1041Mark02, checkedPart2Row1041Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1041

theorem checkedPart2Row1042Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1042 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1042 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1042Mark01]; decide +kernel

theorem checkedPart2Row1042Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1042 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1042 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1042Mark02]; decide +kernel

theorem checkedPart2Row1042Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1042 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1042 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1042Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1042 : indexedFinalGate seedPart2Row1042 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1042) =
      ([1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1042Mark01, checkedPart2Row1042Mark02, checkedPart2Row1042Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1042

theorem checkedPart2Row1043Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1043 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1043 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1043Mark00]; decide +kernel

theorem checkedPart2Row1043Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1043 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1043 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1043Mark01]; decide +kernel

theorem checkedPart2Row1043Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1043 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1043 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1043Mark02]; decide +kernel

theorem checkedPart2Row1043Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1043 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1043 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1043Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1043 : indexedFinalGate seedPart2Row1043 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1043) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1043Mark00, checkedPart2Row1043Mark01, checkedPart2Row1043Mark02, checkedPart2Row1043Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1043

theorem checkedPart2Row1044Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1044 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1044 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1044Mark00]; decide +kernel

theorem checkedPart2Row1044Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1044 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1044 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1044Mark01]; decide +kernel

theorem checkedPart2Row1044Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1044 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1044 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1044Mark02]; decide +kernel

theorem checkedPart2Row1044Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1044 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1044 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1044Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1044 : indexedFinalGate seedPart2Row1044 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1044) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1044Mark00, checkedPart2Row1044Mark01, checkedPart2Row1044Mark02, checkedPart2Row1044Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1044

theorem checkedPart2Row1045Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1045 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1045 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1045Mark01]; decide +kernel

theorem checkedPart2Row1045Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1045 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1045 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1045Mark02]; decide +kernel

theorem checkedPart2Row1045Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1045 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1045 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1045Mark03]; decide +kernel

theorem checkedPart2Row1045Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1045 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1045 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1045Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1045 : indexedFinalGate seedPart2Row1045 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1045) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1045Mark01, checkedPart2Row1045Mark02, checkedPart2Row1045Mark03, checkedPart2Row1045Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1045

theorem checkedPart2Row1046Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1046 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1046 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1046Mark00]; decide +kernel

theorem checkedPart2Row1046Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1046 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1046 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1046Mark01]; decide +kernel

theorem checkedPart2Row1046Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1046 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1046 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1046Mark02]; decide +kernel

theorem checkedPart2Row1046Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1046 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1046 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1046Mark03]; decide +kernel

theorem checkedPart2Row1046Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1046 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1046 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1046Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1046 : indexedFinalGate seedPart2Row1046 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1046) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1046Mark00, checkedPart2Row1046Mark01, checkedPart2Row1046Mark02, checkedPart2Row1046Mark03, checkedPart2Row1046Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1046

theorem checkedPart2Row1047Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1047 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1047 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1047Mark00]; decide +kernel

theorem checkedPart2Row1047Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1047 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1047 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1047Mark01]; decide +kernel

theorem checkedPart2Row1047Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1047 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1047 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1047Mark02]; decide +kernel

theorem checkedPart2Row1047Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1047 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1047 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1047Mark03]; decide +kernel

theorem checkedPart2Row1047Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1047 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1047 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1047Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1047 : indexedFinalGate seedPart2Row1047 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1047) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1047Mark00, checkedPart2Row1047Mark01, checkedPart2Row1047Mark02, checkedPart2Row1047Mark03, checkedPart2Row1047Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1047

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
