module

public import FiniteTopologyThirteenSingle327Residual1829To1837Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1829Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1829 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1829 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1829Mark00]
  decide +kernel

theorem checkedPart2Row1829Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1829 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1829 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1829Mark01]
  decide +kernel

theorem checkedPart2Row1829Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1829 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1829 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1829Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1829 : indexedFinalGate seedPart2Row1829 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1829) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1829Mark00, checkedPart2Row1829Mark01, checkedPart2Row1829Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1829

theorem checkedPart2Row1830Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1830 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1830 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1830Mark00]
  decide +kernel

theorem checkedPart2Row1830Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1830 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1830 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1830Mark01]
  decide +kernel

theorem checkedPart2Row1830Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1830 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1830 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1830Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1830 : indexedFinalGate seedPart2Row1830 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1830) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1830Mark00, checkedPart2Row1830Mark01, checkedPart2Row1830Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1830

theorem checkedPart2Row1831Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1831 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1831 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1831Mark00]
  decide +kernel

theorem checkedPart2Row1831Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1831 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1831 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1831Mark01]
  decide +kernel

theorem checkedPart2Row1831Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1831 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1831 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1831Mark02]
  decide +kernel

theorem checkedPart2Row1831Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1831 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1831 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1831Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1831 : indexedFinalGate seedPart2Row1831 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1831) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1831Mark00, checkedPart2Row1831Mark01, checkedPart2Row1831Mark02, checkedPart2Row1831Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1831

theorem checkedPart2Row1832Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1832 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1832 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1832Mark00]
  decide +kernel

theorem checkedPart2Row1832Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1832 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1832 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1832Mark01]
  decide +kernel

theorem checkedPart2Row1832Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1832 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1832 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1832Mark02]
  decide +kernel

theorem checkedPart2Row1832Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1832 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1832 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1832Mark03]
  decide +kernel

theorem checkedPart2Row1832Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1832 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1832 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1832Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1832 : indexedFinalGate seedPart2Row1832 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1832) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1832Mark00, checkedPart2Row1832Mark01, checkedPart2Row1832Mark02, checkedPart2Row1832Mark03, checkedPart2Row1832Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1832

theorem checkedPart2Row1833Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1833 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1833 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1833Mark00]
  decide +kernel

theorem checkedPart2Row1833Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1833 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1833 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1833Mark01]
  decide +kernel

theorem checkedPart2Row1833Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1833 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1833 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1833Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1833 : indexedFinalGate seedPart2Row1833 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1833) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1833Mark00, checkedPart2Row1833Mark01, checkedPart2Row1833Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1833

theorem checkedPart2Row1834Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1834 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1834 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1834Mark00]
  decide +kernel

theorem checkedPart2Row1834Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1834 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1834 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1834Mark01]
  decide +kernel

theorem checkedPart2Row1834Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1834 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1834 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1834Mark02]
  decide +kernel

theorem checkedPart2Row1834Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1834 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1834 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1834Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1834 : indexedFinalGate seedPart2Row1834 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1834) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1834Mark00, checkedPart2Row1834Mark01, checkedPart2Row1834Mark02, checkedPart2Row1834Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1834

theorem checkedPart2Row1835Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1835 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1835 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1835Mark00]
  decide +kernel

theorem checkedPart2Row1835Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1835 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1835 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1835Mark01]
  decide +kernel

theorem checkedPart2Row1835Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1835 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1835 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1835Mark02]
  decide +kernel

theorem checkedPart2Row1835Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1835 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1835 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1835Mark03]
  decide +kernel

theorem checkedPart2Row1835Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1835 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1835 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1835Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1835 : indexedFinalGate seedPart2Row1835 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1835) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1835Mark00, checkedPart2Row1835Mark01, checkedPart2Row1835Mark02, checkedPart2Row1835Mark03, checkedPart2Row1835Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1835

theorem checkedPart2Row1836Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1836 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1836 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1836Mark00]
  decide +kernel

theorem checkedPart2Row1836Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1836 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1836 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1836Mark01]
  decide +kernel

theorem checkedPart2Row1836Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1836 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1836 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1836Mark02]
  decide +kernel

theorem checkedPart2Row1836Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1836 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1836 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1836Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1836 : indexedFinalGate seedPart2Row1836 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1836) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1836Mark00, checkedPart2Row1836Mark01, checkedPart2Row1836Mark02, checkedPart2Row1836Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1836

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
