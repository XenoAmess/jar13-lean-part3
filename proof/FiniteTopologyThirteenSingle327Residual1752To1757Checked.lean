module

public import FiniteTopologyThirteenSingle327Residual1752To1757Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1752Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1752 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1752 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1752Mark00]
  decide +kernel

theorem checkedPart2Row1752Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1752 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1752 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1752Mark01]
  decide +kernel

theorem checkedPart2Row1752Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1752 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1752 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1752Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1752 : indexedFinalGate seedPart2Row1752 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1752) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1752Mark00, checkedPart2Row1752Mark01, checkedPart2Row1752Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1752

theorem checkedPart2Row1753Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1753 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1753 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1753Mark00]
  decide +kernel

theorem checkedPart2Row1753Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1753 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1753 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1753Mark01]
  decide +kernel

theorem checkedPart2Row1753Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1753 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1753 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1753Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1753 : indexedFinalGate seedPart2Row1753 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1753) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1753Mark00, checkedPart2Row1753Mark01, checkedPart2Row1753Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1753

theorem checkedPart2Row1754Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1754 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1754 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1754Mark00]
  decide +kernel

theorem checkedPart2Row1754Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1754 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1754 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1754Mark01]
  decide +kernel

theorem checkedPart2Row1754Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1754 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1754 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1754Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1754 : indexedFinalGate seedPart2Row1754 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1754) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1754Mark00, checkedPart2Row1754Mark01, checkedPart2Row1754Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1754

theorem checkedPart2Row1755Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1755 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1755 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1755Mark00]
  decide +kernel

theorem checkedPart2Row1755Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1755 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1755 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1755Mark01]
  decide +kernel

theorem checkedPart2Row1755Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1755 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1755 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1755Mark02]
  decide +kernel

theorem checkedPart2Row1755Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1755 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1755 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1755Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1755 : indexedFinalGate seedPart2Row1755 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1755) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1755Mark00, checkedPart2Row1755Mark01, checkedPart2Row1755Mark02, checkedPart2Row1755Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1755

theorem checkedPart2Row1756Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1756 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1756 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1756Mark00]
  decide +kernel

theorem checkedPart2Row1756Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1756 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1756 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1756Mark01]
  decide +kernel

theorem checkedPart2Row1756Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1756 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1756 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1756Mark02]
  decide +kernel

theorem checkedPart2Row1756Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1756 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1756 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1756Mark03]
  decide +kernel

theorem checkedPart2Row1756Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1756 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1756 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1756Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1756 : indexedFinalGate seedPart2Row1756 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1756) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1756Mark00, checkedPart2Row1756Mark01, checkedPart2Row1756Mark02, checkedPart2Row1756Mark03, checkedPart2Row1756Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1756

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
