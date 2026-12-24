module

public import FiniteTopologyThirteenSingle327Residual1611To1619Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1611Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1611 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1611 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1611Mark00]
  decide +kernel

theorem checkedPart2Row1611Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1611 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1611 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1611Mark01]
  decide +kernel

theorem checkedPart2Row1611Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1611 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1611 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1611Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1611 : indexedFinalGate seedPart2Row1611 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1611) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1611Mark00, checkedPart2Row1611Mark01, checkedPart2Row1611Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1611

theorem checkedPart2Row1612Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1612 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1612 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1612Mark00]
  decide +kernel

theorem checkedPart2Row1612Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1612 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1612 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1612Mark01]
  decide +kernel

theorem checkedPart2Row1612Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1612 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1612 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1612Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1612 : indexedFinalGate seedPart2Row1612 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1612) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1612Mark00, checkedPart2Row1612Mark01, checkedPart2Row1612Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1612

theorem checkedPart2Row1613Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1613 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1613 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1613Mark00]
  decide +kernel

theorem checkedPart2Row1613Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1613 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1613 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1613Mark01]
  decide +kernel

theorem checkedPart2Row1613Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1613 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1613 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1613Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1613 : indexedFinalGate seedPart2Row1613 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1613) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1613Mark00, checkedPart2Row1613Mark01, checkedPart2Row1613Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1613

theorem checkedPart2Row1614Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1614 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1614 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1614Mark00]
  decide +kernel

theorem checkedPart2Row1614Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1614 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1614 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1614Mark01]
  decide +kernel

theorem checkedPart2Row1614Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1614 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1614 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1614Mark02]
  decide +kernel

theorem checkedPart2Row1614Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1614 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1614 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1614Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1614 : indexedFinalGate seedPart2Row1614 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1614) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1614Mark00, checkedPart2Row1614Mark01, checkedPart2Row1614Mark02, checkedPart2Row1614Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1614

theorem checkedPart2Row1615Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1615 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1615 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1615Mark00]
  decide +kernel

theorem checkedPart2Row1615Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1615 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1615 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1615Mark01]
  decide +kernel

theorem checkedPart2Row1615Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1615 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1615 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1615Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1615 : indexedFinalGate seedPart2Row1615 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1615) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1615Mark00, checkedPart2Row1615Mark01, checkedPart2Row1615Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1615

theorem checkedPart2Row1616Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1616 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1616 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1616Mark00]
  decide +kernel

theorem checkedPart2Row1616Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1616 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1616 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1616Mark01]
  decide +kernel

theorem checkedPart2Row1616Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1616 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1616 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1616Mark02]
  decide +kernel

theorem checkedPart2Row1616Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1616 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1616 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1616Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1616 : indexedFinalGate seedPart2Row1616 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1616) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1616Mark00, checkedPart2Row1616Mark01, checkedPart2Row1616Mark02, checkedPart2Row1616Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1616

theorem checkedPart2Row1617Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1617 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1617 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1617Mark00]
  decide +kernel

theorem checkedPart2Row1617Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1617 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1617 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1617Mark01]
  decide +kernel

theorem checkedPart2Row1617Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1617 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1617 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1617Mark02]
  decide +kernel

theorem checkedPart2Row1617Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1617 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1617 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1617Mark03]
  decide +kernel

theorem checkedPart2Row1617Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1617 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1617 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1617Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1617 : indexedFinalGate seedPart2Row1617 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1617) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1617Mark00, checkedPart2Row1617Mark01, checkedPart2Row1617Mark02, checkedPart2Row1617Mark03, checkedPart2Row1617Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1617

theorem checkedPart2Row1618Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1618 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1618 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1618Mark00]
  decide +kernel

theorem checkedPart2Row1618Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1618 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1618 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1618Mark01]
  decide +kernel

theorem checkedPart2Row1618Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1618 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1618 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1618Mark02]
  decide +kernel

theorem checkedPart2Row1618Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1618 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1618 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1618Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1618 : indexedFinalGate seedPart2Row1618 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1618) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1618Mark00, checkedPart2Row1618Mark01, checkedPart2Row1618Mark02, checkedPart2Row1618Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1618

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
