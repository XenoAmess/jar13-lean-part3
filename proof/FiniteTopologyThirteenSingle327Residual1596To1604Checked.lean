module

public import FiniteTopologyThirteenSingle327Residual1596To1604Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1596Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1596 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1596 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1596Mark00]
  decide +kernel

theorem checkedPart2Row1596Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1596 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1596 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1596Mark01]
  decide +kernel

theorem checkedPart2Row1596Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1596 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1596 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1596Mark02]
  decide +kernel

theorem checkedPart2Row1596Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1596 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1596 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1596Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1596 : indexedFinalGate seedPart2Row1596 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1596) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1596Mark00, checkedPart2Row1596Mark01, checkedPart2Row1596Mark02, checkedPart2Row1596Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1596

theorem checkedPart2Row1597Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1597 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1597 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1597Mark00]
  decide +kernel

theorem checkedPart2Row1597Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1597 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1597 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1597Mark01]
  decide +kernel

theorem checkedPart2Row1597Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1597 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1597 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1597Mark02]
  decide +kernel

theorem checkedPart2Row1597Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1597 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1597 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1597Mark03]
  decide +kernel

theorem checkedPart2Row1597Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1597 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1597 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1597Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1597 : indexedFinalGate seedPart2Row1597 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1597) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1597Mark00, checkedPart2Row1597Mark01, checkedPart2Row1597Mark02, checkedPart2Row1597Mark03, checkedPart2Row1597Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1597

theorem checkedPart2Row1598Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1598 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1598 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1598Mark00]
  decide +kernel

theorem checkedPart2Row1598Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1598 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1598 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1598Mark01]
  decide +kernel

theorem checkedPart2Row1598Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1598 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1598 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1598Mark02]
  decide +kernel

theorem checkedPart2Row1598Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1598 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1598 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1598Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1598 : indexedFinalGate seedPart2Row1598 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1598) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1598Mark00, checkedPart2Row1598Mark01, checkedPart2Row1598Mark02, checkedPart2Row1598Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1598

theorem checkedPart2Row1599Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1599 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1599 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1599Mark00]
  decide +kernel

theorem checkedPart2Row1599Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1599 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1599 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1599Mark01]
  decide +kernel

theorem checkedPart2Row1599Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1599 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1599 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1599Mark02]
  decide +kernel

theorem checkedPart2Row1599Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1599 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1599 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1599Mark03]
  decide +kernel

theorem checkedPart2Row1599Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1599 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1599 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1599Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1599 : indexedFinalGate seedPart2Row1599 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1599) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1599Mark00, checkedPart2Row1599Mark01, checkedPart2Row1599Mark02, checkedPart2Row1599Mark03, checkedPart2Row1599Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1599

theorem checkedPart2Row1600Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1600 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1600 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1600Mark00]
  decide +kernel

theorem checkedPart2Row1600Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1600 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1600 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1600Mark01]
  decide +kernel

theorem checkedPart2Row1600Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1600 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1600 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1600Mark02]
  decide +kernel

theorem checkedPart2Row1600Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1600 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1600 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1600Mark03]
  decide +kernel

theorem checkedPart2Row1600Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1600 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1600 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1600Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1600 : indexedFinalGate seedPart2Row1600 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1600) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1600Mark00, checkedPart2Row1600Mark01, checkedPart2Row1600Mark02, checkedPart2Row1600Mark03, checkedPart2Row1600Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1600

theorem checkedPart2Row1601Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1601 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1601 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1601Mark00]
  decide +kernel

theorem checkedPart2Row1601Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1601 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1601 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1601Mark01]
  decide +kernel

theorem checkedPart2Row1601Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1601 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1601 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1601Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1601 : indexedFinalGate seedPart2Row1601 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1601) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1601Mark00, checkedPart2Row1601Mark01, checkedPart2Row1601Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1601

theorem checkedPart2Row1602Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1602 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1602 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1602Mark00]
  decide +kernel

theorem checkedPart2Row1602Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1602 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1602 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1602Mark01]
  decide +kernel

theorem checkedPart2Row1602Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1602 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1602 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1602Mark02]
  decide +kernel

theorem checkedPart2Row1602Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1602 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1602 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1602Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1602 : indexedFinalGate seedPart2Row1602 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1602) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1602Mark00, checkedPart2Row1602Mark01, checkedPart2Row1602Mark02, checkedPart2Row1602Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1602

theorem checkedPart2Row1603Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1603 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1603 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1603Mark00]
  decide +kernel

theorem checkedPart2Row1603Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1603 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1603 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1603Mark01]
  decide +kernel

theorem checkedPart2Row1603Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1603 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1603 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1603Mark02]
  decide +kernel

theorem checkedPart2Row1603Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1603 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1603 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1603Mark03]
  decide +kernel

theorem checkedPart2Row1603Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1603 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1603 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1603Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1603 : indexedFinalGate seedPart2Row1603 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1603) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1603Mark00, checkedPart2Row1603Mark01, checkedPart2Row1603Mark02, checkedPart2Row1603Mark03, checkedPart2Row1603Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1603

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
