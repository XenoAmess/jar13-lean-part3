module

public import FiniteTopologyThirteenSingle327Residual1590To1596Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1590Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1590 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1590 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1590Mark00]
  decide +kernel

theorem checkedPart2Row1590Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1590 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1590 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1590Mark01]
  decide +kernel

theorem checkedPart2Row1590Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1590 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1590 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1590Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1590 : indexedFinalGate seedPart2Row1590 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1590) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1590Mark00, checkedPart2Row1590Mark01, checkedPart2Row1590Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1590

theorem checkedPart2Row1591Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1591 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1591 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1591Mark00]
  decide +kernel

theorem checkedPart2Row1591Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1591 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1591 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1591Mark01]
  decide +kernel

theorem checkedPart2Row1591Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1591 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1591 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1591Mark02]
  decide +kernel

theorem checkedPart2Row1591Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1591 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1591 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1591Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1591 : indexedFinalGate seedPart2Row1591 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1591) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1591Mark00, checkedPart2Row1591Mark01, checkedPart2Row1591Mark02, checkedPart2Row1591Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1591

theorem checkedPart2Row1592Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1592 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1592 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1592Mark00]
  decide +kernel

theorem checkedPart2Row1592Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1592 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1592 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1592Mark01]
  decide +kernel

theorem checkedPart2Row1592Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1592 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1592 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1592Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1592 : indexedFinalGate seedPart2Row1592 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1592) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1592Mark00, checkedPart2Row1592Mark01, checkedPart2Row1592Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1592

theorem checkedPart2Row1593Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1593 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1593 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1593Mark00]
  decide +kernel

theorem checkedPart2Row1593Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1593 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1593 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1593Mark01]
  decide +kernel

theorem checkedPart2Row1593Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1593 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1593 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1593Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1593 : indexedFinalGate seedPart2Row1593 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1593) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1593Mark00, checkedPart2Row1593Mark01, checkedPart2Row1593Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1593

theorem checkedPart2Row1594Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1594 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1594 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1594Mark00]
  decide +kernel

theorem checkedPart2Row1594Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1594 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1594 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1594Mark01]
  decide +kernel

theorem checkedPart2Row1594Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1594 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1594 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1594Mark02]
  decide +kernel

theorem checkedPart2Row1594Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1594 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1594 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1594Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1594 : indexedFinalGate seedPart2Row1594 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1594) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1594Mark00, checkedPart2Row1594Mark01, checkedPart2Row1594Mark02, checkedPart2Row1594Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1594

theorem checkedPart2Row1595Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1595 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1595 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1595Mark00]
  decide +kernel

theorem checkedPart2Row1595Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1595 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1595 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1595Mark01]
  decide +kernel

theorem checkedPart2Row1595Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1595 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1595 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1595Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1595 : indexedFinalGate seedPart2Row1595 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1595) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1595Mark00, checkedPart2Row1595Mark01, checkedPart2Row1595Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1595

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
