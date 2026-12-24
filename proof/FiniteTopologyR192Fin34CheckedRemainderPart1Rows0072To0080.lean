module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0072To0080
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0072Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0072 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0072 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0072Mark00]; decide +kernel

theorem checkedPart1Row0072Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0072 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0072 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0072Mark01]; decide +kernel

theorem checkedPart1Row0072Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0072 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0072 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0072Mark02]; decide +kernel

theorem checkedPart1Row0072Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0072 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0072 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0072Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0072 : indexedFinalGate seedPart1Row0072 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0072) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0072Mark00, checkedPart1Row0072Mark01, checkedPart1Row0072Mark02, checkedPart1Row0072Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0072

theorem checkedPart1Row0073Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0073 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0073 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0073Mark00]; decide +kernel

theorem checkedPart1Row0073Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0073 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0073 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0073Mark01]; decide +kernel

theorem checkedPart1Row0073Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0073 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0073 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0073Mark02]; decide +kernel

theorem checkedPart1Row0073Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0073 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0073 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0073Mark03]; decide +kernel

theorem checkedPart1Row0073Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0073 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0073 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0073Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0073 : indexedFinalGate seedPart1Row0073 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0073) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0073Mark00, checkedPart1Row0073Mark01, checkedPart1Row0073Mark02, checkedPart1Row0073Mark03, checkedPart1Row0073Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0073

theorem checkedPart1Row0074Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0074 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0074 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0074Mark00]; decide +kernel

theorem checkedPart1Row0074Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0074 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0074 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0074Mark01]; decide +kernel

theorem checkedPart1Row0074Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0074 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0074 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0074Mark02]; decide +kernel

theorem checkedPart1Row0074Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0074 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0074 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0074Mark03]; decide +kernel

theorem checkedPart1Row0074Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0074 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0074 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0074Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0074 : indexedFinalGate seedPart1Row0074 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0074) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0074Mark00, checkedPart1Row0074Mark01, checkedPart1Row0074Mark02, checkedPart1Row0074Mark03, checkedPart1Row0074Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0074

theorem checkedPart1Row0075Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0075 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0075 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0075Mark00]; decide +kernel

theorem checkedPart1Row0075Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0075 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0075 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0075Mark01]; decide +kernel

theorem checkedPart1Row0075Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0075 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0075 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0075Mark02]; decide +kernel

theorem checkedPart1Row0075Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0075 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0075 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0075Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0075 : indexedFinalGate seedPart1Row0075 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0075) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0075Mark00, checkedPart1Row0075Mark01, checkedPart1Row0075Mark02, checkedPart1Row0075Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0075

theorem checkedPart1Row0076Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0076 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0076 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0076Mark00]; decide +kernel

theorem checkedPart1Row0076Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0076 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0076 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0076Mark01]; decide +kernel

theorem checkedPart1Row0076Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0076 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0076 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0076Mark02]; decide +kernel

theorem checkedPart1Row0076Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0076 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0076 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0076Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0076 : indexedFinalGate seedPart1Row0076 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0076) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0076Mark00, checkedPart1Row0076Mark01, checkedPart1Row0076Mark02, checkedPart1Row0076Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0076

theorem checkedPart1Row0077Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0077 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0077 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0077Mark00]; decide +kernel

theorem checkedPart1Row0077Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0077 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0077 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0077Mark01]; decide +kernel

theorem checkedPart1Row0077Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0077 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0077 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0077Mark02]; decide +kernel

theorem checkedPart1Row0077Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0077 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0077 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0077Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0077 : indexedFinalGate seedPart1Row0077 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0077) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0077Mark00, checkedPart1Row0077Mark01, checkedPart1Row0077Mark02, checkedPart1Row0077Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0077

theorem checkedPart1Row0078Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0078 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0078 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0078Mark00]; decide +kernel

theorem checkedPart1Row0078Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0078 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0078 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0078Mark01]; decide +kernel

theorem checkedPart1Row0078Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0078 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0078 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0078Mark02]; decide +kernel

theorem checkedPart1Row0078Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0078 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0078 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0078Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0078 : indexedFinalGate seedPart1Row0078 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0078) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0078Mark00, checkedPart1Row0078Mark01, checkedPart1Row0078Mark02, checkedPart1Row0078Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0078

theorem checkedPart1Row0079Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0079 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0079 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0079Mark00]; decide +kernel

theorem checkedPart1Row0079Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0079 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0079 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0079Mark01]; decide +kernel

theorem checkedPart1Row0079Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0079 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0079 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0079Mark02]; decide +kernel

theorem checkedPart1Row0079Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0079 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0079 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0079Mark03]; decide +kernel

theorem checkedPart1Row0079Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0079 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0079 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0079Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0079 : indexedFinalGate seedPart1Row0079 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0079) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0079Mark00, checkedPart1Row0079Mark01, checkedPart1Row0079Mark02, checkedPart1Row0079Mark03, checkedPart1Row0079Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0079

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
