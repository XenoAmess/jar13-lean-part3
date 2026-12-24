module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0056To0064
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0056Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0056 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0056 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0056Mark00]; decide +kernel

theorem checkedPart2Row0056Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0056 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0056 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0056Mark01]; decide +kernel

theorem checkedPart2Row0056Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0056 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0056 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0056Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0056 : indexedFinalGate seedPart2Row0056 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0056) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0056Mark00, checkedPart2Row0056Mark01, checkedPart2Row0056Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0056

theorem checkedPart2Row0057Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0057 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0057 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0057Mark00]; decide +kernel

theorem checkedPart2Row0057Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0057 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0057 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0057Mark01]; decide +kernel

theorem checkedPart2Row0057Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0057 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0057 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0057Mark02]; decide +kernel

theorem checkedPart2Row0057Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0057 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0057 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0057Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0057 : indexedFinalGate seedPart2Row0057 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0057) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0057Mark00, checkedPart2Row0057Mark01, checkedPart2Row0057Mark02, checkedPart2Row0057Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0057

theorem checkedPart2Row0058Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0058 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0058 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0058Mark00]; decide +kernel

theorem checkedPart2Row0058Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0058 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0058 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0058Mark01]; decide +kernel

theorem checkedPart2Row0058Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0058 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0058 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0058Mark02]; decide +kernel

theorem checkedPart2Row0058Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0058 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0058 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0058Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0058 : indexedFinalGate seedPart2Row0058 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0058) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0058Mark00, checkedPart2Row0058Mark01, checkedPart2Row0058Mark02, checkedPart2Row0058Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0058

theorem checkedPart2Row0059Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0059 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0059 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0059Mark00]; decide +kernel

theorem checkedPart2Row0059Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0059 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0059 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0059Mark01]; decide +kernel

theorem checkedPart2Row0059Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0059 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0059 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0059Mark02]; decide +kernel

theorem checkedPart2Row0059Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0059 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0059 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0059Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0059 : indexedFinalGate seedPart2Row0059 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0059) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0059Mark00, checkedPart2Row0059Mark01, checkedPart2Row0059Mark02, checkedPart2Row0059Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0059

theorem checkedPart2Row0060Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0060 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0060 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0060Mark00]; decide +kernel

theorem checkedPart2Row0060Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0060 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0060 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0060Mark01]; decide +kernel

theorem checkedPart2Row0060Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0060 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0060 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0060Mark02]; decide +kernel

theorem checkedPart2Row0060Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0060 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0060 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0060Mark03]; decide +kernel

theorem checkedPart2Row0060Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0060 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0060 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0060Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0060 : indexedFinalGate seedPart2Row0060 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0060) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0060Mark00, checkedPart2Row0060Mark01, checkedPart2Row0060Mark02, checkedPart2Row0060Mark03, checkedPart2Row0060Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0060

theorem checkedPart2Row0061Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0061 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0061 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0061Mark00]; decide +kernel

theorem checkedPart2Row0061Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0061 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0061 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0061Mark01]; decide +kernel

theorem checkedPart2Row0061Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0061 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0061 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0061Mark02]; decide +kernel

theorem checkedPart2Row0061Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0061 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0061 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0061Mark03]; decide +kernel

theorem checkedPart2Row0061Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0061 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0061 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0061Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0061 : indexedFinalGate seedPart2Row0061 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0061) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0061Mark00, checkedPart2Row0061Mark01, checkedPart2Row0061Mark02, checkedPart2Row0061Mark03, checkedPart2Row0061Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0061

theorem checkedPart2Row0062Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0062 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0062 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0062Mark00]; decide +kernel

theorem checkedPart2Row0062Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0062 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0062 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0062Mark01]; decide +kernel

theorem checkedPart2Row0062Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0062 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0062 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0062Mark02]; decide +kernel

theorem checkedPart2Row0062Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0062 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0062 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0062Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0062 : indexedFinalGate seedPart2Row0062 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0062) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0062Mark00, checkedPart2Row0062Mark01, checkedPart2Row0062Mark02, checkedPart2Row0062Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0062

theorem checkedPart2Row0063Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0063 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0063 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0063Mark00]; decide +kernel

theorem checkedPart2Row0063Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0063 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0063 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0063Mark01]; decide +kernel

theorem checkedPart2Row0063Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0063 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0063 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0063Mark02]; decide +kernel

theorem checkedPart2Row0063Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0063 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0063 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0063Mark03]; decide +kernel

theorem checkedPart2Row0063Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0063 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0063 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0063Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0063 : indexedFinalGate seedPart2Row0063 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0063) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0063Mark00, checkedPart2Row0063Mark01, checkedPart2Row0063Mark02, checkedPart2Row0063Mark03, checkedPart2Row0063Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0063

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
