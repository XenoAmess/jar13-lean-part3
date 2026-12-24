module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0968To0976
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0968Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0968 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0968 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0968Mark00]; decide +kernel

theorem checkedPart2Row0968Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0968 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0968 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0968Mark01]; decide +kernel

theorem checkedPart2Row0968Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0968 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0968 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0968Mark02]; decide +kernel

theorem checkedPart2Row0968Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0968 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0968 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0968Mark03]; decide +kernel

theorem checkedPart2Row0968Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0968 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0968 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0968Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0968 : indexedFinalGate seedPart2Row0968 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0968) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0968Mark00, checkedPart2Row0968Mark01, checkedPart2Row0968Mark02, checkedPart2Row0968Mark03, checkedPart2Row0968Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0968

theorem checkedPart2Row0969Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0969 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0969 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0969Mark00]; decide +kernel

theorem checkedPart2Row0969Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0969 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0969 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0969Mark01]; decide +kernel

theorem checkedPart2Row0969Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0969 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0969 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0969Mark02]; decide +kernel

theorem checkedPart2Row0969Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0969 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0969 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0969Mark03]; decide +kernel

theorem checkedPart2Row0969Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0969 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0969 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0969Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0969 : indexedFinalGate seedPart2Row0969 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0969) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0969Mark00, checkedPart2Row0969Mark01, checkedPart2Row0969Mark02, checkedPart2Row0969Mark03, checkedPart2Row0969Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0969

theorem checkedPart2Row0970Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0970 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0970 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0970Mark00]; decide +kernel

theorem checkedPart2Row0970Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0970 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0970 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0970Mark01]; decide +kernel

theorem checkedPart2Row0970Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0970 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0970 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0970Mark02]; decide +kernel

theorem checkedPart2Row0970Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0970 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0970 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0970Mark03]; decide +kernel

theorem checkedPart2Row0970Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0970 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0970 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0970Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0970 : indexedFinalGate seedPart2Row0970 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0970) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0970Mark00, checkedPart2Row0970Mark01, checkedPart2Row0970Mark02, checkedPart2Row0970Mark03, checkedPart2Row0970Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0970

theorem checkedPart2Row0971Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0971 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0971 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0971Mark00]; decide +kernel

theorem checkedPart2Row0971Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0971 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0971 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0971Mark01]; decide +kernel

theorem checkedPart2Row0971Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0971 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0971 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0971Mark02]; decide +kernel

theorem checkedPart2Row0971Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0971 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0971 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0971Mark03]; decide +kernel

theorem checkedPart2Row0971Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0971 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0971 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0971Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0971 : indexedFinalGate seedPart2Row0971 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0971) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0971Mark00, checkedPart2Row0971Mark01, checkedPart2Row0971Mark02, checkedPart2Row0971Mark03, checkedPart2Row0971Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0971

theorem checkedPart2Row0972Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0972 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0972 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0972Mark00]; decide +kernel

theorem checkedPart2Row0972Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0972 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0972 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0972Mark01]; decide +kernel

theorem checkedPart2Row0972Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0972 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0972 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0972Mark02]; decide +kernel

theorem checkedPart2Row0972Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0972 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0972 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0972Mark03]; decide +kernel

theorem checkedPart2Row0972Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0972 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0972 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0972Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0972 : indexedFinalGate seedPart2Row0972 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0972) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0972Mark00, checkedPart2Row0972Mark01, checkedPart2Row0972Mark02, checkedPart2Row0972Mark03, checkedPart2Row0972Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0972

theorem checkedPart2Row0973Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0973 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0973 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0973Mark00]; decide +kernel

theorem checkedPart2Row0973Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0973 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0973 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0973Mark01]; decide +kernel

theorem checkedPart2Row0973Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0973 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0973 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0973Mark02]; decide +kernel

theorem checkedPart2Row0973Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0973 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0973 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0973Mark03]; decide +kernel

theorem checkedPart2Row0973Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0973 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0973 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0973Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0973 : indexedFinalGate seedPart2Row0973 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0973) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0973Mark00, checkedPart2Row0973Mark01, checkedPart2Row0973Mark02, checkedPart2Row0973Mark03, checkedPart2Row0973Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0973

theorem checkedPart2Row0974Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0974 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0974 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0974Mark00]; decide +kernel

theorem checkedPart2Row0974Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0974 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0974 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0974Mark01]; decide +kernel

theorem checkedPart2Row0974Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0974 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0974 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0974Mark02]; decide +kernel

theorem checkedPart2Row0974Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0974 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0974 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0974Mark03]; decide +kernel

theorem checkedPart2Row0974Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0974 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0974 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0974Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0974 : indexedFinalGate seedPart2Row0974 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0974) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0974Mark00, checkedPart2Row0974Mark01, checkedPart2Row0974Mark02, checkedPart2Row0974Mark03, checkedPart2Row0974Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0974

theorem checkedPart2Row0975Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0975 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0975 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0975Mark00]; decide +kernel

theorem checkedPart2Row0975Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0975 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0975 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0975Mark01]; decide +kernel

theorem checkedPart2Row0975Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0975 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0975 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0975Mark02]; decide +kernel

theorem checkedPart2Row0975Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0975 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0975 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0975Mark03]; decide +kernel

theorem checkedPart2Row0975Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0975 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0975 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0975Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0975 : indexedFinalGate seedPart2Row0975 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0975) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0975Mark00, checkedPart2Row0975Mark01, checkedPart2Row0975Mark02, checkedPart2Row0975Mark03, checkedPart2Row0975Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0975

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
