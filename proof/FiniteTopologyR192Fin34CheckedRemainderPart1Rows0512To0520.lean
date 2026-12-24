module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0512To0520
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0512Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0512 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0512 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0512Mark00]; decide +kernel

theorem checkedPart1Row0512Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0512 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0512 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0512Mark01]; decide +kernel

theorem checkedPart1Row0512Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0512 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0512 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0512Mark02]; decide +kernel

theorem checkedPart1Row0512Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0512 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0512 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0512Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0512 : indexedFinalGate seedPart1Row0512 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0512) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0512Mark00, checkedPart1Row0512Mark01, checkedPart1Row0512Mark02, checkedPart1Row0512Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0512

theorem checkedPart1Row0513Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0513 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0513 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0513Mark00]; decide +kernel

theorem checkedPart1Row0513Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0513 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0513 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0513Mark01]; decide +kernel

theorem checkedPart1Row0513Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0513 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0513 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0513Mark02]; decide +kernel

theorem checkedPart1Row0513Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0513 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0513 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0513Mark03]; decide +kernel

theorem checkedPart1Row0513Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0513 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0513 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0513Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0513 : indexedFinalGate seedPart1Row0513 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0513) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0513Mark00, checkedPart1Row0513Mark01, checkedPart1Row0513Mark02, checkedPart1Row0513Mark03, checkedPart1Row0513Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0513

theorem checkedPart1Row0514Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0514 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0514 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0514Mark00]; decide +kernel

theorem checkedPart1Row0514Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0514 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0514 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0514Mark01]; decide +kernel

theorem checkedPart1Row0514Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0514 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0514 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0514Mark02]; decide +kernel

theorem checkedPart1Row0514Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0514 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0514 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0514Mark03]; decide +kernel

theorem checkedPart1Row0514Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0514 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0514 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0514Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0514 : indexedFinalGate seedPart1Row0514 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0514) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0514Mark00, checkedPart1Row0514Mark01, checkedPart1Row0514Mark02, checkedPart1Row0514Mark03, checkedPart1Row0514Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0514

theorem checkedPart1Row0515Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0515 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0515 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0515Mark00]; decide +kernel

theorem checkedPart1Row0515Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0515 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0515 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0515Mark01]; decide +kernel

theorem checkedPart1Row0515Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0515 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0515 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0515Mark02]; decide +kernel

theorem checkedPart1Row0515Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0515 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0515 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0515Mark03]; decide +kernel

theorem checkedPart1Row0515Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0515 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0515 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0515Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0515 : indexedFinalGate seedPart1Row0515 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0515) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0515Mark00, checkedPart1Row0515Mark01, checkedPart1Row0515Mark02, checkedPart1Row0515Mark03, checkedPart1Row0515Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0515

theorem checkedPart1Row0516Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0516 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0516 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0516Mark00]; decide +kernel

theorem checkedPart1Row0516Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0516 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0516 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0516Mark01]; decide +kernel

theorem checkedPart1Row0516Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0516 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0516 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0516Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0516 : indexedFinalGate seedPart1Row0516 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0516) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0516Mark00, checkedPart1Row0516Mark01, checkedPart1Row0516Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0516

theorem checkedPart1Row0517Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0517 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0517 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0517Mark00]; decide +kernel

theorem checkedPart1Row0517Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0517 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0517 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0517Mark01]; decide +kernel

theorem checkedPart1Row0517Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0517 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0517 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0517Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0517 : indexedFinalGate seedPart1Row0517 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0517) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0517Mark00, checkedPart1Row0517Mark01, checkedPart1Row0517Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0517

theorem checkedPart1Row0518Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0518 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0518 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0518Mark00]; decide +kernel

theorem checkedPart1Row0518Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0518 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0518 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0518Mark01]; decide +kernel

theorem checkedPart1Row0518Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0518 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0518 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0518Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0518 : indexedFinalGate seedPart1Row0518 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0518) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0518Mark00, checkedPart1Row0518Mark01, checkedPart1Row0518Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0518

theorem checkedPart1Row0519Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0519 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0519 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0519Mark00]; decide +kernel

theorem checkedPart1Row0519Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0519 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0519 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0519Mark01]; decide +kernel

theorem checkedPart1Row0519Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0519 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0519 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0519Mark02]; decide +kernel

theorem checkedPart1Row0519Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0519 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0519 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0519Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0519 : indexedFinalGate seedPart1Row0519 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0519) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0519Mark00, checkedPart1Row0519Mark01, checkedPart1Row0519Mark02, checkedPart1Row0519Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0519

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
