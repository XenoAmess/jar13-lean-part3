module

public import FiniteTopologyThirteenSingle327Residual1845To1853Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1845Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1845 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1845 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1845Mark00]
  decide +kernel

theorem checkedPart2Row1845Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1845 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1845 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1845Mark01]
  decide +kernel

theorem checkedPart2Row1845Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1845 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1845 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1845Mark02]
  decide +kernel

theorem checkedPart2Row1845Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1845 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1845 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1845Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1845 : indexedFinalGate seedPart2Row1845 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1845) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1845Mark00, checkedPart2Row1845Mark01, checkedPart2Row1845Mark02, checkedPart2Row1845Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1845

theorem checkedPart2Row1846Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1846 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1846 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1846Mark00]
  decide +kernel

theorem checkedPart2Row1846Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1846 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1846 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1846Mark01]
  decide +kernel

theorem checkedPart2Row1846Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1846 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1846 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1846Mark02]
  decide +kernel

theorem checkedPart2Row1846Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1846 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1846 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1846Mark03]
  decide +kernel

theorem checkedPart2Row1846Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1846 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1846 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1846Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1846 : indexedFinalGate seedPart2Row1846 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1846) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1846Mark00, checkedPart2Row1846Mark01, checkedPart2Row1846Mark02, checkedPart2Row1846Mark03, checkedPart2Row1846Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1846

theorem checkedPart2Row1847Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1847 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1847 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1847Mark00]
  decide +kernel

theorem checkedPart2Row1847Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1847 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1847 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1847Mark01]
  decide +kernel

theorem checkedPart2Row1847Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1847 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1847 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1847Mark02]
  decide +kernel

theorem checkedPart2Row1847Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1847 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1847 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1847Mark03]
  decide +kernel

theorem checkedPart2Row1847Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1847 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1847 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1847Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1847 : indexedFinalGate seedPart2Row1847 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1847) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1847Mark00, checkedPart2Row1847Mark01, checkedPart2Row1847Mark02, checkedPart2Row1847Mark03, checkedPart2Row1847Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1847

theorem checkedPart2Row1848Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1848 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1848 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1848Mark00]
  decide +kernel

theorem checkedPart2Row1848Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1848 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1848 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1848Mark01]
  decide +kernel

theorem checkedPart2Row1848Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1848 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1848 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1848Mark02]
  decide +kernel

theorem checkedPart2Row1848Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1848 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1848 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1848Mark03]
  decide +kernel

theorem checkedPart2Row1848Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1848 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1848 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1848Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1848 : indexedFinalGate seedPart2Row1848 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1848) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1848Mark00, checkedPart2Row1848Mark01, checkedPart2Row1848Mark02, checkedPart2Row1848Mark03, checkedPart2Row1848Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1848

theorem checkedPart2Row1849Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1849 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1849 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1849Mark00]
  decide +kernel

theorem checkedPart2Row1849Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1849 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1849 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1849Mark01]
  decide +kernel

theorem checkedPart2Row1849Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1849 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1849 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1849Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1849 : indexedFinalGate seedPart2Row1849 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1849) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1849Mark00, checkedPart2Row1849Mark01, checkedPart2Row1849Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1849

theorem checkedPart2Row1850Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1850 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1850 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1850Mark00]
  decide +kernel

theorem checkedPart2Row1850Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1850 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1850 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1850Mark01]
  decide +kernel

theorem checkedPart2Row1850Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1850 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1850 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1850Mark02]
  decide +kernel

theorem checkedPart2Row1850Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1850 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1850 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1850Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1850 : indexedFinalGate seedPart2Row1850 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1850) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1850Mark00, checkedPart2Row1850Mark01, checkedPart2Row1850Mark02, checkedPart2Row1850Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1850

theorem checkedPart2Row1851Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1851 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1851 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1851Mark00]
  decide +kernel

theorem checkedPart2Row1851Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1851 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1851 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1851Mark01]
  decide +kernel

theorem checkedPart2Row1851Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1851 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1851 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1851Mark02]
  decide +kernel

theorem checkedPart2Row1851Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1851 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1851 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1851Mark03]
  decide +kernel

theorem checkedPart2Row1851Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1851 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1851 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1851Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1851 : indexedFinalGate seedPart2Row1851 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1851) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1851Mark00, checkedPart2Row1851Mark01, checkedPart2Row1851Mark02, checkedPart2Row1851Mark03, checkedPart2Row1851Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1851

theorem checkedPart2Row1852Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1852 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1852 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1852Mark00]
  decide +kernel

theorem checkedPart2Row1852Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1852 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1852 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1852Mark01]
  decide +kernel

theorem checkedPart2Row1852Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1852 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1852 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1852Mark02]
  decide +kernel

theorem checkedPart2Row1852Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1852 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1852 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1852Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1852 : indexedFinalGate seedPart2Row1852 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1852) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1852Mark00, checkedPart2Row1852Mark01, checkedPart2Row1852Mark02, checkedPart2Row1852Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1852

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
