module

public import FiniteTopologyThirteenSingle327Residual1623To1631Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1623Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1623 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1623 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1623Mark00]
  decide +kernel

theorem checkedPart2Row1623Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1623 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1623 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1623Mark01]
  decide +kernel

theorem checkedPart2Row1623Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1623 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1623 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1623Mark02]
  decide +kernel

theorem checkedPart2Row1623Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1623 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1623 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1623Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1623 : indexedFinalGate seedPart2Row1623 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1623) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1623Mark00, checkedPart2Row1623Mark01, checkedPart2Row1623Mark02, checkedPart2Row1623Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1623

theorem checkedPart2Row1624Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1624 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1624 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1624Mark00]
  decide +kernel

theorem checkedPart2Row1624Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1624 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1624 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1624Mark01]
  decide +kernel

theorem checkedPart2Row1624Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1624 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1624 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1624Mark02]
  decide +kernel

theorem checkedPart2Row1624Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1624 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1624 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1624Mark03]
  decide +kernel

theorem checkedPart2Row1624Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1624 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1624 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1624Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1624 : indexedFinalGate seedPart2Row1624 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1624) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1624Mark00, checkedPart2Row1624Mark01, checkedPart2Row1624Mark02, checkedPart2Row1624Mark03, checkedPart2Row1624Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1624

theorem checkedPart2Row1625Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1625 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1625 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1625Mark00]
  decide +kernel

theorem checkedPart2Row1625Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1625 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1625 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1625Mark01]
  decide +kernel

theorem checkedPart2Row1625Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1625 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1625 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1625Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1625 : indexedFinalGate seedPart2Row1625 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1625) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1625Mark00, checkedPart2Row1625Mark01, checkedPart2Row1625Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1625

theorem checkedPart2Row1626Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1626 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1626 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1626Mark00]
  decide +kernel

theorem checkedPart2Row1626Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1626 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1626 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1626Mark01]
  decide +kernel

theorem checkedPart2Row1626Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1626 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1626 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1626Mark02]
  decide +kernel

theorem checkedPart2Row1626Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1626 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1626 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1626Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1626 : indexedFinalGate seedPart2Row1626 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1626) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1626Mark00, checkedPart2Row1626Mark01, checkedPart2Row1626Mark02, checkedPart2Row1626Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1626

theorem checkedPart2Row1627Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1627 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1627 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1627Mark00]
  decide +kernel

theorem checkedPart2Row1627Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1627 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1627 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1627Mark01]
  decide +kernel

theorem checkedPart2Row1627Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1627 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1627 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1627Mark02]
  decide +kernel

theorem checkedPart2Row1627Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1627 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1627 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1627Mark03]
  decide +kernel

theorem checkedPart2Row1627Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1627 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1627 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1627Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1627 : indexedFinalGate seedPart2Row1627 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1627) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1627Mark00, checkedPart2Row1627Mark01, checkedPart2Row1627Mark02, checkedPart2Row1627Mark03, checkedPart2Row1627Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1627

theorem checkedPart2Row1628Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1628 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1628 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1628Mark00]
  decide +kernel

theorem checkedPart2Row1628Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1628 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1628 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1628Mark01]
  decide +kernel

theorem checkedPart2Row1628Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1628 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1628 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1628Mark02]
  decide +kernel

theorem checkedPart2Row1628Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1628 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1628 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1628Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1628 : indexedFinalGate seedPart2Row1628 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1628) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1628Mark00, checkedPart2Row1628Mark01, checkedPart2Row1628Mark02, checkedPart2Row1628Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1628

theorem checkedPart2Row1629Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1629 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1629 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1629Mark00]
  decide +kernel

theorem checkedPart2Row1629Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1629 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1629 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1629Mark01]
  decide +kernel

theorem checkedPart2Row1629Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1629 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1629 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1629Mark02]
  decide +kernel

theorem checkedPart2Row1629Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1629 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1629 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1629Mark03]
  decide +kernel

theorem checkedPart2Row1629Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1629 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1629 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1629Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1629 : indexedFinalGate seedPart2Row1629 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1629) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1629Mark00, checkedPart2Row1629Mark01, checkedPart2Row1629Mark02, checkedPart2Row1629Mark03, checkedPart2Row1629Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1629

theorem checkedPart2Row1630Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1630 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1630 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1630Mark00]
  decide +kernel

theorem checkedPart2Row1630Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1630 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1630 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1630Mark01]
  decide +kernel

theorem checkedPart2Row1630Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1630 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1630 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1630Mark02]
  decide +kernel

theorem checkedPart2Row1630Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1630 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1630 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1630Mark03]
  decide +kernel

theorem checkedPart2Row1630Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1630 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1630 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1630Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1630 : indexedFinalGate seedPart2Row1630 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1630) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1630Mark00, checkedPart2Row1630Mark01, checkedPart2Row1630Mark02, checkedPart2Row1630Mark03, checkedPart2Row1630Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1630

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
