module

public import FiniteTopologyThirteenSingle327Residual1808To1816Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1808Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1808 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1808 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1808Mark00]
  decide +kernel

theorem checkedPart2Row1808Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1808 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1808 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1808Mark01]
  decide +kernel

theorem checkedPart2Row1808Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1808 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1808 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1808Mark02]
  decide +kernel

theorem checkedPart2Row1808Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1808 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1808 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1808Mark03]
  decide +kernel

theorem checkedPart2Row1808Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1808 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1808 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1808Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1808 : indexedFinalGate seedPart2Row1808 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1808) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1808Mark00, checkedPart2Row1808Mark01, checkedPart2Row1808Mark02, checkedPart2Row1808Mark03, checkedPart2Row1808Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1808

theorem checkedPart2Row1809Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1809 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1809 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1809Mark00]
  decide +kernel

theorem checkedPart2Row1809Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1809 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1809 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1809Mark01]
  decide +kernel

theorem checkedPart2Row1809Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1809 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1809 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1809Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1809 : indexedFinalGate seedPart2Row1809 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1809) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1809Mark00, checkedPart2Row1809Mark01, checkedPart2Row1809Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1809

theorem checkedPart2Row1810Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1810 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1810 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1810Mark00]
  decide +kernel

theorem checkedPart2Row1810Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1810 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1810 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1810Mark01]
  decide +kernel

theorem checkedPart2Row1810Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1810 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1810 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1810Mark02]
  decide +kernel

theorem checkedPart2Row1810Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1810 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1810 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1810Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1810 : indexedFinalGate seedPart2Row1810 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1810) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1810Mark00, checkedPart2Row1810Mark01, checkedPart2Row1810Mark02, checkedPart2Row1810Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1810

theorem checkedPart2Row1811Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1811 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1811 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1811Mark00]
  decide +kernel

theorem checkedPart2Row1811Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1811 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1811 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1811Mark01]
  decide +kernel

theorem checkedPart2Row1811Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1811 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1811 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1811Mark02]
  decide +kernel

theorem checkedPart2Row1811Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1811 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1811 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1811Mark03]
  decide +kernel

theorem checkedPart2Row1811Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1811 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1811 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1811Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1811 : indexedFinalGate seedPart2Row1811 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1811) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1811Mark00, checkedPart2Row1811Mark01, checkedPart2Row1811Mark02, checkedPart2Row1811Mark03, checkedPart2Row1811Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1811

theorem checkedPart2Row1812Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1812 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1812 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1812Mark00]
  decide +kernel

theorem checkedPart2Row1812Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1812 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1812 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1812Mark01]
  decide +kernel

theorem checkedPart2Row1812Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1812 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1812 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1812Mark02]
  decide +kernel

theorem checkedPart2Row1812Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1812 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1812 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1812Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1812 : indexedFinalGate seedPart2Row1812 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1812) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1812Mark00, checkedPart2Row1812Mark01, checkedPart2Row1812Mark02, checkedPart2Row1812Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1812

theorem checkedPart2Row1813Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1813 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1813 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1813Mark00]
  decide +kernel

theorem checkedPart2Row1813Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1813 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1813 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1813Mark01]
  decide +kernel

theorem checkedPart2Row1813Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1813 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1813 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1813Mark02]
  decide +kernel

theorem checkedPart2Row1813Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1813 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1813 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1813Mark03]
  decide +kernel

theorem checkedPart2Row1813Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1813 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1813 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1813Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1813 : indexedFinalGate seedPart2Row1813 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1813) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1813Mark00, checkedPart2Row1813Mark01, checkedPart2Row1813Mark02, checkedPart2Row1813Mark03, checkedPart2Row1813Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1813

theorem checkedPart2Row1814Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1814 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1814 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1814Mark00]
  decide +kernel

theorem checkedPart2Row1814Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1814 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1814 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1814Mark01]
  decide +kernel

theorem checkedPart2Row1814Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1814 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1814 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1814Mark02]
  decide +kernel

theorem checkedPart2Row1814Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1814 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1814 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1814Mark03]
  decide +kernel

theorem checkedPart2Row1814Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1814 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1814 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1814Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1814 : indexedFinalGate seedPart2Row1814 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1814) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1814Mark00, checkedPart2Row1814Mark01, checkedPart2Row1814Mark02, checkedPart2Row1814Mark03, checkedPart2Row1814Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1814

theorem checkedPart2Row1815Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1815 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1815 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1815Mark00]
  decide +kernel

theorem checkedPart2Row1815Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1815 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1815 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1815Mark01]
  decide +kernel

theorem checkedPart2Row1815Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1815 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1815 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1815Mark02]
  decide +kernel

theorem checkedPart2Row1815Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1815 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1815 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1815Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1815 : indexedFinalGate seedPart2Row1815 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1815) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1815Mark00, checkedPart2Row1815Mark01, checkedPart2Row1815Mark02, checkedPart2Row1815Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1815

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
