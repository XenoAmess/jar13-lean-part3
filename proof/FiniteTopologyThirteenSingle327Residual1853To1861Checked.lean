module

public import FiniteTopologyThirteenSingle327Residual1853To1861Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1853Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1853 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1853 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1853Mark00]
  decide +kernel

theorem checkedPart2Row1853Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1853 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1853 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1853Mark01]
  decide +kernel

theorem checkedPart2Row1853Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1853 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1853 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1853Mark02]
  decide +kernel

theorem checkedPart2Row1853Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1853 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1853 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1853Mark03]
  decide +kernel

theorem checkedPart2Row1853Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1853 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1853 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1853Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1853 : indexedFinalGate seedPart2Row1853 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1853) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1853Mark00, checkedPart2Row1853Mark01, checkedPart2Row1853Mark02, checkedPart2Row1853Mark03, checkedPart2Row1853Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1853

theorem checkedPart2Row1854Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1854 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1854 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1854Mark00]
  decide +kernel

theorem checkedPart2Row1854Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1854 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1854 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1854Mark01]
  decide +kernel

theorem checkedPart2Row1854Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1854 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1854 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1854Mark02]
  decide +kernel

theorem checkedPart2Row1854Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1854 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1854 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1854Mark03]
  decide +kernel

theorem checkedPart2Row1854Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1854 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1854 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1854Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1854 : indexedFinalGate seedPart2Row1854 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1854) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1854Mark00, checkedPart2Row1854Mark01, checkedPart2Row1854Mark02, checkedPart2Row1854Mark03, checkedPart2Row1854Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1854

theorem checkedPart2Row1855Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1855 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1855 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1855Mark00]
  decide +kernel

theorem checkedPart2Row1855Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1855 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1855 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1855Mark01]
  decide +kernel

theorem checkedPart2Row1855Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1855 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1855 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1855Mark02]
  decide +kernel

theorem checkedPart2Row1855Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1855 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1855 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1855Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1855 : indexedFinalGate seedPart2Row1855 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1855) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1855Mark00, checkedPart2Row1855Mark01, checkedPart2Row1855Mark02, checkedPart2Row1855Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1855

theorem checkedPart2Row1856Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1856 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1856 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1856Mark00]
  decide +kernel

theorem checkedPart2Row1856Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1856 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1856 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1856Mark01]
  decide +kernel

theorem checkedPart2Row1856Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1856 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1856 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1856Mark02]
  decide +kernel

theorem checkedPart2Row1856Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1856 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1856 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1856Mark03]
  decide +kernel

theorem checkedPart2Row1856Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1856 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1856 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1856Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1856 : indexedFinalGate seedPart2Row1856 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1856) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1856Mark00, checkedPart2Row1856Mark01, checkedPart2Row1856Mark02, checkedPart2Row1856Mark03, checkedPart2Row1856Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1856

theorem checkedPart2Row1857Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1857 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1857 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1857Mark00]
  decide +kernel

theorem checkedPart2Row1857Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1857 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1857 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1857Mark01]
  decide +kernel

theorem checkedPart2Row1857Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1857 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1857 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1857Mark02]
  decide +kernel

theorem checkedPart2Row1857Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1857 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1857 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1857Mark03]
  decide +kernel

theorem checkedPart2Row1857Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1857 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1857 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1857Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1857 : indexedFinalGate seedPart2Row1857 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1857) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1857Mark00, checkedPart2Row1857Mark01, checkedPart2Row1857Mark02, checkedPart2Row1857Mark03, checkedPart2Row1857Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1857

theorem checkedPart2Row1858Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1858 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1858 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1858Mark00]
  decide +kernel

theorem checkedPart2Row1858Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1858 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1858 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1858Mark01]
  decide +kernel

theorem checkedPart2Row1858Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1858 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1858 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1858Mark02]
  decide +kernel

theorem checkedPart2Row1858Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1858 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1858 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1858Mark03]
  decide +kernel

theorem checkedPart2Row1858Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1858 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1858 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1858Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1858 : indexedFinalGate seedPart2Row1858 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1858) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1858Mark00, checkedPart2Row1858Mark01, checkedPart2Row1858Mark02, checkedPart2Row1858Mark03, checkedPart2Row1858Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1858

theorem checkedPart2Row1859Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1859 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1859 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1859Mark00]
  decide +kernel

theorem checkedPart2Row1859Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1859 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1859 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1859Mark01]
  decide +kernel

theorem checkedPart2Row1859Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1859 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1859 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1859Mark02]
  decide +kernel

theorem checkedPart2Row1859Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1859 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1859 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1859Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1859 : indexedFinalGate seedPart2Row1859 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1859) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1859Mark00, checkedPart2Row1859Mark01, checkedPart2Row1859Mark02, checkedPart2Row1859Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1859

theorem checkedPart2Row1860Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1860 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1860 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1860Mark00]
  decide +kernel

theorem checkedPart2Row1860Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1860 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1860 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1860Mark01]
  decide +kernel

theorem checkedPart2Row1860Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1860 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1860 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1860Mark02]
  decide +kernel

theorem checkedPart2Row1860Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1860 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1860 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1860Mark03]
  decide +kernel

theorem checkedPart2Row1860Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1860 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1860 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1860Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1860 : indexedFinalGate seedPart2Row1860 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1860) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1860Mark00, checkedPart2Row1860Mark01, checkedPart2Row1860Mark02, checkedPart2Row1860Mark03, checkedPart2Row1860Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1860

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
