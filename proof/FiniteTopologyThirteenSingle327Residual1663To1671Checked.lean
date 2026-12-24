module

public import FiniteTopologyThirteenSingle327Residual1663To1671Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1663Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1663 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1663 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1663Mark00]
  decide +kernel

theorem checkedPart2Row1663Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1663 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1663 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1663Mark01]
  decide +kernel

theorem checkedPart2Row1663Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1663 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1663 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1663Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1663 : indexedFinalGate seedPart2Row1663 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1663) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1663Mark00, checkedPart2Row1663Mark01, checkedPart2Row1663Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1663

theorem checkedPart2Row1664Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1664 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1664 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1664Mark00]
  decide +kernel

theorem checkedPart2Row1664Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1664 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1664 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1664Mark01]
  decide +kernel

theorem checkedPart2Row1664Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1664 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1664 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1664Mark02]
  decide +kernel

theorem checkedPart2Row1664Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1664 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1664 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1664Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1664 : indexedFinalGate seedPart2Row1664 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1664) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1664Mark00, checkedPart2Row1664Mark01, checkedPart2Row1664Mark02, checkedPart2Row1664Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1664

theorem checkedPart2Row1665Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1665 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1665 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1665Mark00]
  decide +kernel

theorem checkedPart2Row1665Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1665 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1665 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1665Mark01]
  decide +kernel

theorem checkedPart2Row1665Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1665 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1665 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1665Mark02]
  decide +kernel

theorem checkedPart2Row1665Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1665 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1665 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1665Mark03]
  decide +kernel

theorem checkedPart2Row1665Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1665 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1665 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1665Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1665 : indexedFinalGate seedPart2Row1665 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1665) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1665Mark00, checkedPart2Row1665Mark01, checkedPart2Row1665Mark02, checkedPart2Row1665Mark03, checkedPart2Row1665Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1665

theorem checkedPart2Row1666Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1666 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1666 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1666Mark00]
  decide +kernel

theorem checkedPart2Row1666Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1666 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1666 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1666Mark01]
  decide +kernel

theorem checkedPart2Row1666Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1666 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1666 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1666Mark02]
  decide +kernel

theorem checkedPart2Row1666Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1666 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1666 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1666Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1666 : indexedFinalGate seedPart2Row1666 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1666) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1666Mark00, checkedPart2Row1666Mark01, checkedPart2Row1666Mark02, checkedPart2Row1666Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1666

theorem checkedPart2Row1667Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1667 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1667 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1667Mark00]
  decide +kernel

theorem checkedPart2Row1667Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1667 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1667 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1667Mark01]
  decide +kernel

theorem checkedPart2Row1667Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1667 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1667 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1667Mark02]
  decide +kernel

theorem checkedPart2Row1667Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1667 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1667 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1667Mark03]
  decide +kernel

theorem checkedPart2Row1667Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1667 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1667 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1667Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1667 : indexedFinalGate seedPart2Row1667 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1667) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1667Mark00, checkedPart2Row1667Mark01, checkedPart2Row1667Mark02, checkedPart2Row1667Mark03, checkedPart2Row1667Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1667

theorem checkedPart2Row1668Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1668 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1668 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1668Mark00]
  decide +kernel

theorem checkedPart2Row1668Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1668 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1668 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1668Mark01]
  decide +kernel

theorem checkedPart2Row1668Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1668 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1668 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1668Mark02]
  decide +kernel

theorem checkedPart2Row1668Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1668 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1668 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1668Mark03]
  decide +kernel

theorem checkedPart2Row1668Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1668 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1668 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1668Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1668 : indexedFinalGate seedPart2Row1668 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1668) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1668Mark00, checkedPart2Row1668Mark01, checkedPart2Row1668Mark02, checkedPart2Row1668Mark03, checkedPart2Row1668Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1668

theorem checkedPart2Row1669Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1669 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1669 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1669Mark00]
  decide +kernel

theorem checkedPart2Row1669Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1669 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1669 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1669Mark01]
  decide +kernel

theorem checkedPart2Row1669Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1669 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1669 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1669Mark02]
  decide +kernel

theorem checkedPart2Row1669Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1669 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1669 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1669Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1669 : indexedFinalGate seedPart2Row1669 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1669) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1669Mark00, checkedPart2Row1669Mark01, checkedPart2Row1669Mark02, checkedPart2Row1669Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1669

theorem checkedPart2Row1670Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1670 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1670 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1670Mark00]
  decide +kernel

theorem checkedPart2Row1670Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1670 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1670 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1670Mark01]
  decide +kernel

theorem checkedPart2Row1670Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1670 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1670 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1670Mark02]
  decide +kernel

theorem checkedPart2Row1670Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1670 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1670 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1670Mark03]
  decide +kernel

theorem checkedPart2Row1670Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1670 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1670 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1670Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1670 : indexedFinalGate seedPart2Row1670 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1670) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1670Mark00, checkedPart2Row1670Mark01, checkedPart2Row1670Mark02, checkedPart2Row1670Mark03, checkedPart2Row1670Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1670

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
