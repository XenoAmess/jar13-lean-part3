module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0592To0600
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0592Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0592 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0592 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0592Mark00]; decide +kernel

theorem checkedPart2Row0592Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0592 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0592 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0592Mark01]; decide +kernel

theorem checkedPart2Row0592Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0592 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0592 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0592Mark02]; decide +kernel

theorem checkedPart2Row0592Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0592 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0592 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0592Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0592 : indexedFinalGate seedPart2Row0592 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0592) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0592Mark00, checkedPart2Row0592Mark01, checkedPart2Row0592Mark02, checkedPart2Row0592Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0592

theorem checkedPart2Row0593Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0593 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0593 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0593Mark00]; decide +kernel

theorem checkedPart2Row0593Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0593 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0593 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0593Mark01]; decide +kernel

theorem checkedPart2Row0593Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0593 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0593 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0593Mark02]; decide +kernel

theorem checkedPart2Row0593Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0593 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0593 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0593Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0593 : indexedFinalGate seedPart2Row0593 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0593) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0593Mark00, checkedPart2Row0593Mark01, checkedPart2Row0593Mark02, checkedPart2Row0593Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0593

theorem checkedPart2Row0594Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0594 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0594 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0594Mark00]; decide +kernel

theorem checkedPart2Row0594Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0594 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0594 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0594Mark01]; decide +kernel

theorem checkedPart2Row0594Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0594 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0594 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0594Mark02]; decide +kernel

theorem checkedPart2Row0594Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0594 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0594 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0594Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0594 : indexedFinalGate seedPart2Row0594 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0594) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0594Mark00, checkedPart2Row0594Mark01, checkedPart2Row0594Mark02, checkedPart2Row0594Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0594

theorem checkedPart2Row0595Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0595 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0595 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0595Mark00]; decide +kernel

theorem checkedPart2Row0595Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0595 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0595 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0595Mark01]; decide +kernel

theorem checkedPart2Row0595Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0595 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0595 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0595Mark02]; decide +kernel

theorem checkedPart2Row0595Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0595 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0595 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0595Mark03]; decide +kernel

theorem checkedPart2Row0595Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0595 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0595 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0595Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0595 : indexedFinalGate seedPart2Row0595 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0595) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0595Mark00, checkedPart2Row0595Mark01, checkedPart2Row0595Mark02, checkedPart2Row0595Mark03, checkedPart2Row0595Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0595

theorem checkedPart2Row0596Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0596 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0596 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0596Mark00]; decide +kernel

theorem checkedPart2Row0596Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0596 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0596 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0596Mark01]; decide +kernel

theorem checkedPart2Row0596Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0596 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0596 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0596Mark02]; decide +kernel

theorem checkedPart2Row0596Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0596 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0596 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0596Mark03]; decide +kernel

theorem checkedPart2Row0596Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0596 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0596 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0596Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0596 : indexedFinalGate seedPart2Row0596 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0596) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0596Mark00, checkedPart2Row0596Mark01, checkedPart2Row0596Mark02, checkedPart2Row0596Mark03, checkedPart2Row0596Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0596

theorem checkedPart2Row0597Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0597 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0597 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0597Mark00]; decide +kernel

theorem checkedPart2Row0597Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0597 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0597 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0597Mark01]; decide +kernel

theorem checkedPart2Row0597Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0597 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0597 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0597Mark02]; decide +kernel

theorem checkedPart2Row0597Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0597 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0597 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0597Mark03]; decide +kernel

theorem checkedPart2Row0597Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0597 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0597 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0597Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0597 : indexedFinalGate seedPart2Row0597 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0597) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0597Mark00, checkedPart2Row0597Mark01, checkedPart2Row0597Mark02, checkedPart2Row0597Mark03, checkedPart2Row0597Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0597

theorem checkedPart2Row0598Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0598 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0598 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0598Mark00]; decide +kernel

theorem checkedPart2Row0598Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0598 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0598 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0598Mark01]; decide +kernel

theorem checkedPart2Row0598Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0598 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0598 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0598Mark02]; decide +kernel

theorem checkedPart2Row0598Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0598 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0598 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0598Mark03]; decide +kernel

theorem checkedPart2Row0598Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0598 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0598 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0598Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0598 : indexedFinalGate seedPart2Row0598 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0598) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0598Mark00, checkedPart2Row0598Mark01, checkedPart2Row0598Mark02, checkedPart2Row0598Mark03, checkedPart2Row0598Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0598

theorem checkedPart2Row0599Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0599 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0599 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0599Mark00]; decide +kernel

theorem checkedPart2Row0599Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0599 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0599 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0599Mark01]; decide +kernel

theorem checkedPart2Row0599Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0599 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0599 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0599Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0599 : indexedFinalGate seedPart2Row0599 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0599) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0599Mark00, checkedPart2Row0599Mark01, checkedPart2Row0599Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0599

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
