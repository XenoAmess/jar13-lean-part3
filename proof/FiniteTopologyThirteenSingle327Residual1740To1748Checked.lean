module

public import FiniteTopologyThirteenSingle327Residual1740To1748Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1740Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1740 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1740 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1740Mark00]
  decide +kernel

theorem checkedPart2Row1740Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1740 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1740 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1740Mark01]
  decide +kernel

theorem checkedPart2Row1740Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1740 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1740 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1740Mark02]
  decide +kernel

theorem checkedPart2Row1740Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1740 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1740 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1740Mark03]
  decide +kernel

theorem checkedPart2Row1740Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1740 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1740 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1740Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1740 : indexedFinalGate seedPart2Row1740 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1740) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1740Mark00, checkedPart2Row1740Mark01, checkedPart2Row1740Mark02, checkedPart2Row1740Mark03, checkedPart2Row1740Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1740

theorem checkedPart2Row1741Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1741 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1741 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1741Mark00]
  decide +kernel

theorem checkedPart2Row1741Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1741 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1741 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1741Mark01]
  decide +kernel

theorem checkedPart2Row1741Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1741 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1741 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1741Mark02]
  decide +kernel

theorem checkedPart2Row1741Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1741 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1741 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1741Mark03]
  decide +kernel

theorem checkedPart2Row1741Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1741 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1741 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1741Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1741 : indexedFinalGate seedPart2Row1741 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1741) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1741Mark00, checkedPart2Row1741Mark01, checkedPart2Row1741Mark02, checkedPart2Row1741Mark03, checkedPart2Row1741Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1741

theorem checkedPart2Row1742Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1742 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1742 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1742Mark00]
  decide +kernel

theorem checkedPart2Row1742Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1742 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1742 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1742Mark01]
  decide +kernel

theorem checkedPart2Row1742Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1742 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1742 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1742Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1742 : indexedFinalGate seedPart2Row1742 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1742) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1742Mark00, checkedPart2Row1742Mark01, checkedPart2Row1742Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1742

theorem checkedPart2Row1743Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1743 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1743 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1743Mark00]
  decide +kernel

theorem checkedPart2Row1743Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1743 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1743 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1743Mark01]
  decide +kernel

theorem checkedPart2Row1743Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1743 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1743 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1743Mark02]
  decide +kernel

theorem checkedPart2Row1743Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1743 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1743 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1743Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1743 : indexedFinalGate seedPart2Row1743 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1743) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1743Mark00, checkedPart2Row1743Mark01, checkedPart2Row1743Mark02, checkedPart2Row1743Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1743

theorem checkedPart2Row1744Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1744 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1744 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1744Mark00]
  decide +kernel

theorem checkedPart2Row1744Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1744 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1744 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1744Mark01]
  decide +kernel

theorem checkedPart2Row1744Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1744 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1744 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1744Mark02]
  decide +kernel

theorem checkedPart2Row1744Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1744 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1744 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1744Mark03]
  decide +kernel

theorem checkedPart2Row1744Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1744 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1744 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1744Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1744 : indexedFinalGate seedPart2Row1744 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1744) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1744Mark00, checkedPart2Row1744Mark01, checkedPart2Row1744Mark02, checkedPart2Row1744Mark03, checkedPart2Row1744Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1744

theorem checkedPart2Row1745Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1745 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1745 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1745Mark00]
  decide +kernel

theorem checkedPart2Row1745Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1745 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1745 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1745Mark01]
  decide +kernel

theorem checkedPart2Row1745Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1745 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1745 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1745Mark02]
  decide +kernel

theorem checkedPart2Row1745Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1745 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1745 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1745Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1745 : indexedFinalGate seedPart2Row1745 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1745) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1745Mark00, checkedPart2Row1745Mark01, checkedPart2Row1745Mark02, checkedPart2Row1745Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1745

theorem checkedPart2Row1746Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1746 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1746 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1746Mark00]
  decide +kernel

theorem checkedPart2Row1746Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1746 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1746 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1746Mark01]
  decide +kernel

theorem checkedPart2Row1746Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1746 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1746 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1746Mark02]
  decide +kernel

theorem checkedPart2Row1746Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1746 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1746 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1746Mark03]
  decide +kernel

theorem checkedPart2Row1746Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1746 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1746 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1746Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1746 : indexedFinalGate seedPart2Row1746 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1746) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1746Mark00, checkedPart2Row1746Mark01, checkedPart2Row1746Mark02, checkedPart2Row1746Mark03, checkedPart2Row1746Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1746

theorem checkedPart2Row1747Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1747 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1747 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1747Mark00]
  decide +kernel

theorem checkedPart2Row1747Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1747 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1747 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1747Mark01]
  decide +kernel

theorem checkedPart2Row1747Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1747 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1747 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1747Mark02]
  decide +kernel

theorem checkedPart2Row1747Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1747 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1747 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1747Mark03]
  decide +kernel

theorem checkedPart2Row1747Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1747 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1747 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1747Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1747 : indexedFinalGate seedPart2Row1747 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1747) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1747Mark00, checkedPart2Row1747Mark01, checkedPart2Row1747Mark02, checkedPart2Row1747Mark03, checkedPart2Row1747Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1747

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
