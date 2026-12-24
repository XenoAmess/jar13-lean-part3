module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0120To0128
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0120Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0120 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0120 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0120Mark00]; decide +kernel

theorem checkedPart1Row0120Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0120 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0120 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0120Mark01]; decide +kernel

theorem checkedPart1Row0120Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0120 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0120 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0120Mark02]; decide +kernel

theorem checkedPart1Row0120Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0120 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0120 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0120Mark03]; decide +kernel

theorem checkedPart1Row0120Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0120 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0120 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0120Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0120 : indexedFinalGate seedPart1Row0120 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0120) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0120Mark00, checkedPart1Row0120Mark01, checkedPart1Row0120Mark02, checkedPart1Row0120Mark03, checkedPart1Row0120Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0120

theorem checkedPart1Row0121Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0121 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0121 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0121Mark00]; decide +kernel

theorem checkedPart1Row0121Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0121 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0121 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0121Mark01]; decide +kernel

theorem checkedPart1Row0121Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0121 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0121 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0121Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0121 : indexedFinalGate seedPart1Row0121 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0121) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0121Mark00, checkedPart1Row0121Mark01, checkedPart1Row0121Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0121

theorem checkedPart1Row0122Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0122 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0122 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0122Mark00]; decide +kernel

theorem checkedPart1Row0122Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0122 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0122 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0122Mark01]; decide +kernel

theorem checkedPart1Row0122Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0122 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0122 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0122Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0122 : indexedFinalGate seedPart1Row0122 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0122) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0122Mark00, checkedPart1Row0122Mark01, checkedPart1Row0122Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0122

theorem checkedPart1Row0123Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0123 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0123 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0123Mark00]; decide +kernel

theorem checkedPart1Row0123Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0123 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0123 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0123Mark01]; decide +kernel

theorem checkedPart1Row0123Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0123 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0123 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0123Mark02]; decide +kernel

theorem checkedPart1Row0123Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0123 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0123 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0123Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0123 : indexedFinalGate seedPart1Row0123 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0123) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0123Mark00, checkedPart1Row0123Mark01, checkedPart1Row0123Mark02, checkedPart1Row0123Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0123

theorem checkedPart1Row0124Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0124 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0124 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0124Mark00]; decide +kernel

theorem checkedPart1Row0124Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0124 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0124 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0124Mark01]; decide +kernel

theorem checkedPart1Row0124Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0124 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0124 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0124Mark02]; decide +kernel

theorem checkedPart1Row0124Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0124 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0124 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0124Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0124 : indexedFinalGate seedPart1Row0124 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0124) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0124Mark00, checkedPart1Row0124Mark01, checkedPart1Row0124Mark02, checkedPart1Row0124Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0124

theorem checkedPart1Row0125Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0125 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0125 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0125Mark00]; decide +kernel

theorem checkedPart1Row0125Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0125 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0125 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0125Mark01]; decide +kernel

theorem checkedPart1Row0125Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0125 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0125 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0125Mark02]; decide +kernel

theorem checkedPart1Row0125Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0125 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0125 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0125Mark03]; decide +kernel

theorem checkedPart1Row0125Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0125 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0125 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0125Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0125 : indexedFinalGate seedPart1Row0125 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0125) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0125Mark00, checkedPart1Row0125Mark01, checkedPart1Row0125Mark02, checkedPart1Row0125Mark03, checkedPart1Row0125Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0125

theorem checkedPart1Row0126Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0126 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0126 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0126Mark00]; decide +kernel

theorem checkedPart1Row0126Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0126 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0126 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0126Mark01]; decide +kernel

theorem checkedPart1Row0126Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0126 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0126 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0126Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0126 : indexedFinalGate seedPart1Row0126 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0126) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0126Mark00, checkedPart1Row0126Mark01, checkedPart1Row0126Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0126

theorem checkedPart1Row0127Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0127 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0127 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0127Mark00]; decide +kernel

theorem checkedPart1Row0127Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0127 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0127 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0127Mark01]; decide +kernel

theorem checkedPart1Row0127Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0127 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0127 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0127Mark02]; decide +kernel

theorem checkedPart1Row0127Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0127 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0127 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0127Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0127 : indexedFinalGate seedPart1Row0127 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0127) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0127Mark00, checkedPart1Row0127Mark01, checkedPart1Row0127Mark02, checkedPart1Row0127Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0127

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
