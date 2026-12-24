module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0048To0056
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0048Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0048 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0048 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0048Mark00]; decide +kernel

theorem checkedPart2Row0048Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0048 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0048 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0048Mark01]; decide +kernel

theorem checkedPart2Row0048Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0048 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0048 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0048Mark02]; decide +kernel

theorem checkedPart2Row0048Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0048 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0048 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0048Mark03]; decide +kernel

theorem checkedPart2Row0048Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0048 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0048 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0048Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0048 : indexedFinalGate seedPart2Row0048 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0048) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0048Mark00, checkedPart2Row0048Mark01, checkedPart2Row0048Mark02, checkedPart2Row0048Mark03, checkedPart2Row0048Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0048

theorem checkedPart2Row0049Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0049 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0049 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0049Mark00]; decide +kernel

theorem checkedPart2Row0049Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0049 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0049 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0049Mark01]; decide +kernel

theorem checkedPart2Row0049Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0049 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0049 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0049Mark02]; decide +kernel

theorem checkedPart2Row0049Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0049 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0049 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0049Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0049 : indexedFinalGate seedPart2Row0049 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0049) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0049Mark00, checkedPart2Row0049Mark01, checkedPart2Row0049Mark02, checkedPart2Row0049Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0049

theorem checkedPart2Row0050Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0050 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0050 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0050Mark00]; decide +kernel

theorem checkedPart2Row0050Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0050 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0050 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0050Mark01]; decide +kernel

theorem checkedPart2Row0050Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0050 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0050 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0050Mark02]; decide +kernel

theorem checkedPart2Row0050Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0050 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0050 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0050Mark03]; decide +kernel

theorem checkedPart2Row0050Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0050 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0050 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0050Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0050 : indexedFinalGate seedPart2Row0050 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0050) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0050Mark00, checkedPart2Row0050Mark01, checkedPart2Row0050Mark02, checkedPart2Row0050Mark03, checkedPart2Row0050Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0050

theorem checkedPart2Row0051Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0051 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0051 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0051Mark00]; decide +kernel

theorem checkedPart2Row0051Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0051 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0051 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0051Mark01]; decide +kernel

theorem checkedPart2Row0051Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0051 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0051 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0051Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0051 : indexedFinalGate seedPart2Row0051 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0051) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0051Mark00, checkedPart2Row0051Mark01, checkedPart2Row0051Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0051

theorem checkedPart2Row0052Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0052 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0052 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0052Mark00]; decide +kernel

theorem checkedPart2Row0052Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0052 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0052 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0052Mark01]; decide +kernel

theorem checkedPart2Row0052Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0052 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0052 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0052Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0052 : indexedFinalGate seedPart2Row0052 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0052) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0052Mark00, checkedPart2Row0052Mark01, checkedPart2Row0052Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0052

theorem checkedPart2Row0053Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0053 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0053 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0053Mark00]; decide +kernel

theorem checkedPart2Row0053Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0053 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0053 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0053Mark01]; decide +kernel

theorem checkedPart2Row0053Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0053 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0053 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0053Mark02]; decide +kernel

theorem checkedPart2Row0053Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0053 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0053 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0053Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0053 : indexedFinalGate seedPart2Row0053 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0053) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0053Mark00, checkedPart2Row0053Mark01, checkedPart2Row0053Mark02, checkedPart2Row0053Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0053

theorem checkedPart2Row0054Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0054 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0054 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0054Mark00]; decide +kernel

theorem checkedPart2Row0054Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0054 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0054 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0054Mark01]; decide +kernel

theorem checkedPart2Row0054Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0054 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0054 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0054Mark02]; decide +kernel

theorem checkedPart2Row0054Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0054 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0054 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0054Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0054 : indexedFinalGate seedPart2Row0054 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0054) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0054Mark00, checkedPart2Row0054Mark01, checkedPart2Row0054Mark02, checkedPart2Row0054Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0054

theorem checkedPart2Row0055Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0055 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0055 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0055Mark00]; decide +kernel

theorem checkedPart2Row0055Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0055 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0055 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0055Mark01]; decide +kernel

theorem checkedPart2Row0055Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0055 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0055 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0055Mark02]; decide +kernel

theorem checkedPart2Row0055Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0055 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0055 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0055Mark03]; decide +kernel

theorem checkedPart2Row0055Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0055 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0055 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0055Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0055 : indexedFinalGate seedPart2Row0055 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0055) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0055Mark00, checkedPart2Row0055Mark01, checkedPart2Row0055Mark02, checkedPart2Row0055Mark03, checkedPart2Row0055Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0055

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
