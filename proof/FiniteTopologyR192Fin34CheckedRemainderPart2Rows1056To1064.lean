module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1056To1064
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1056Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1056 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1056 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1056Mark01]; decide +kernel

theorem checkedPart2Row1056Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1056 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1056 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1056Mark02]; decide +kernel

theorem checkedPart2Row1056Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1056 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1056 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1056Mark03]; decide +kernel

theorem checkedPart2Row1056Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1056 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1056 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1056Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1056 : indexedFinalGate seedPart2Row1056 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1056) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1056Mark01, checkedPart2Row1056Mark02, checkedPart2Row1056Mark03, checkedPart2Row1056Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1056

theorem checkedPart2Row1057Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1057 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1057 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1057Mark00]; decide +kernel

theorem checkedPart2Row1057Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1057 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1057 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1057Mark01]; decide +kernel

theorem checkedPart2Row1057Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1057 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1057 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1057Mark02]; decide +kernel

theorem checkedPart2Row1057Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1057 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1057 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1057Mark03]; decide +kernel

theorem checkedPart2Row1057Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1057 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1057 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1057Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1057 : indexedFinalGate seedPart2Row1057 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1057) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1057Mark00, checkedPart2Row1057Mark01, checkedPart2Row1057Mark02, checkedPart2Row1057Mark03, checkedPart2Row1057Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1057

theorem checkedPart2Row1058Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1058 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1058 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1058Mark00]; decide +kernel

theorem checkedPart2Row1058Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1058 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1058 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1058Mark01]; decide +kernel

theorem checkedPart2Row1058Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1058 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1058 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1058Mark02]; decide +kernel

theorem checkedPart2Row1058Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1058 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1058 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1058Mark03]; decide +kernel

theorem checkedPart2Row1058Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1058 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1058 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1058Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1058 : indexedFinalGate seedPart2Row1058 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1058) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1058Mark00, checkedPart2Row1058Mark01, checkedPart2Row1058Mark02, checkedPart2Row1058Mark03, checkedPart2Row1058Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1058

theorem checkedPart2Row1059Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1059 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1059 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1059Mark01]; decide +kernel

theorem checkedPart2Row1059Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1059 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1059 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1059Mark02]; decide +kernel

theorem checkedPart2Row1059Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1059 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1059 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1059Mark03]; decide +kernel

theorem checkedPart2Row1059Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1059 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1059 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1059Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1059 : indexedFinalGate seedPart2Row1059 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1059) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1059Mark01, checkedPart2Row1059Mark02, checkedPart2Row1059Mark03, checkedPart2Row1059Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1059

theorem checkedPart2Row1060Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1060 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1060 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1060Mark00]; decide +kernel

theorem checkedPart2Row1060Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1060 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1060 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1060Mark01]; decide +kernel

theorem checkedPart2Row1060Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1060 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1060 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1060Mark02]; decide +kernel

theorem checkedPart2Row1060Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1060 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1060 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1060Mark03]; decide +kernel

theorem checkedPart2Row1060Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1060 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1060 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1060Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1060 : indexedFinalGate seedPart2Row1060 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1060) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1060Mark00, checkedPart2Row1060Mark01, checkedPart2Row1060Mark02, checkedPart2Row1060Mark03, checkedPart2Row1060Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1060

theorem checkedPart2Row1061Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1061 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1061 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1061Mark00]; decide +kernel

theorem checkedPart2Row1061Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1061 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1061 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1061Mark01]; decide +kernel

theorem checkedPart2Row1061Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1061 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1061 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1061Mark02]; decide +kernel

theorem checkedPart2Row1061Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1061 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1061 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1061Mark03]; decide +kernel

theorem checkedPart2Row1061Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1061 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1061 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1061Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1061 : indexedFinalGate seedPart2Row1061 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1061) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1061Mark00, checkedPart2Row1061Mark01, checkedPart2Row1061Mark02, checkedPart2Row1061Mark03, checkedPart2Row1061Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1061

theorem checkedPart2Row1062Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1062 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1062 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1062Mark01]; decide +kernel

theorem checkedPart2Row1062Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1062 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1062 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1062Mark02]; decide +kernel

theorem checkedPart2Row1062Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1062 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1062 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1062Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1062 : indexedFinalGate seedPart2Row1062 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1062) =
      ([1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1062Mark01, checkedPart2Row1062Mark02, checkedPart2Row1062Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1062

theorem checkedPart2Row1063Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1063 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1063 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1063Mark00]; decide +kernel

theorem checkedPart2Row1063Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1063 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1063 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1063Mark01]; decide +kernel

theorem checkedPart2Row1063Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1063 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1063 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1063Mark02]; decide +kernel

theorem checkedPart2Row1063Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1063 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1063 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1063Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1063 : indexedFinalGate seedPart2Row1063 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1063) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1063Mark00, checkedPart2Row1063Mark01, checkedPart2Row1063Mark02, checkedPart2Row1063Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1063

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
