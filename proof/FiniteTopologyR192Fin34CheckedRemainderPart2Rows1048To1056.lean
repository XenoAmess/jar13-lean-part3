module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1048To1056
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1048Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1048 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1048 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1048Mark00]; decide +kernel

theorem checkedPart2Row1048Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1048 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1048 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1048Mark01]; decide +kernel

theorem checkedPart2Row1048Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1048 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1048 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1048Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1048 : indexedFinalGate seedPart2Row1048 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1048) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1048Mark00, checkedPart2Row1048Mark01, checkedPart2Row1048Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1048

theorem checkedPart2Row1049Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1049 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1049 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1049Mark00]; decide +kernel

theorem checkedPart2Row1049Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1049 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1049 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1049Mark01]; decide +kernel

theorem checkedPart2Row1049Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1049 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1049 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1049Mark02]; decide +kernel

theorem checkedPart2Row1049Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1049 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1049 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1049Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1049 : indexedFinalGate seedPart2Row1049 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1049) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1049Mark00, checkedPart2Row1049Mark01, checkedPart2Row1049Mark02, checkedPart2Row1049Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1049

theorem checkedPart2Row1050Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1050 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1050 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1050Mark00]; decide +kernel

theorem checkedPart2Row1050Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1050 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1050 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1050Mark01]; decide +kernel

theorem checkedPart2Row1050Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1050 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1050 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1050Mark02]; decide +kernel

theorem checkedPart2Row1050Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1050 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1050 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1050Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1050 : indexedFinalGate seedPart2Row1050 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1050) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1050Mark00, checkedPart2Row1050Mark01, checkedPart2Row1050Mark02, checkedPart2Row1050Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1050

theorem checkedPart2Row1051Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1051 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1051 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1051Mark01]; decide +kernel

theorem checkedPart2Row1051Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1051 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1051 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1051Mark02]; decide +kernel

theorem checkedPart2Row1051Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1051 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1051 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1051Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1051 : indexedFinalGate seedPart2Row1051 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1051) =
      ([1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1051Mark01, checkedPart2Row1051Mark02, checkedPart2Row1051Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1051

theorem checkedPart2Row1052Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1052 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1052 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1052Mark00]; decide +kernel

theorem checkedPart2Row1052Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1052 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1052 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1052Mark01]; decide +kernel

theorem checkedPart2Row1052Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1052 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1052 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1052Mark02]; decide +kernel

theorem checkedPart2Row1052Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1052 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1052 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1052Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1052 : indexedFinalGate seedPart2Row1052 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1052) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1052Mark00, checkedPart2Row1052Mark01, checkedPart2Row1052Mark02, checkedPart2Row1052Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1052

theorem checkedPart2Row1053Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1053 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1053 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1053Mark00]; decide +kernel

theorem checkedPart2Row1053Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1053 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1053 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1053Mark01]; decide +kernel

theorem checkedPart2Row1053Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1053 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1053 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1053Mark02]; decide +kernel

theorem checkedPart2Row1053Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1053 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1053 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1053Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1053 : indexedFinalGate seedPart2Row1053 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1053) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1053Mark00, checkedPart2Row1053Mark01, checkedPart2Row1053Mark02, checkedPart2Row1053Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1053

theorem checkedPart2Row1054Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1054 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1054 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1054Mark00]; decide +kernel

theorem checkedPart2Row1054Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1054 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1054 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1054Mark01]; decide +kernel

theorem checkedPart2Row1054Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1054 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1054 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1054Mark02]; decide +kernel

theorem checkedPart2Row1054Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1054 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1054 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1054Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1054 : indexedFinalGate seedPart2Row1054 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1054) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1054Mark00, checkedPart2Row1054Mark01, checkedPart2Row1054Mark02, checkedPart2Row1054Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1054

theorem checkedPart2Row1055Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1055 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1055 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1055Mark00]; decide +kernel

theorem checkedPart2Row1055Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1055 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1055 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1055Mark01]; decide +kernel

theorem checkedPart2Row1055Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1055 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1055 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1055Mark02]; decide +kernel

theorem checkedPart2Row1055Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1055 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1055 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1055Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1055 : indexedFinalGate seedPart2Row1055 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1055) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1055Mark00, checkedPart2Row1055Mark01, checkedPart2Row1055Mark02, checkedPart2Row1055Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1055

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
