module

public import FiniteTopologyThirteenSingle327Residual1748To1752Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1748Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1748 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1748 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1748Mark00]
  decide +kernel

theorem checkedPart2Row1748Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1748 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1748 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1748Mark01]
  decide +kernel

theorem checkedPart2Row1748Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1748 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1748 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1748Mark02]
  decide +kernel

theorem checkedPart2Row1748Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1748 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1748 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1748Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1748 : indexedFinalGate seedPart2Row1748 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1748) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1748Mark00, checkedPart2Row1748Mark01, checkedPart2Row1748Mark02, checkedPart2Row1748Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1748

theorem checkedPart2Row1749Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1749 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1749 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1749Mark00]
  decide +kernel

theorem checkedPart2Row1749Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1749 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1749 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1749Mark01]
  decide +kernel

theorem checkedPart2Row1749Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1749 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1749 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1749Mark02]
  decide +kernel

theorem checkedPart2Row1749Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1749 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1749 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1749Mark03]
  decide +kernel

theorem checkedPart2Row1749Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1749 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1749 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1749Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1749 : indexedFinalGate seedPart2Row1749 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1749) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1749Mark00, checkedPart2Row1749Mark01, checkedPart2Row1749Mark02, checkedPart2Row1749Mark03, checkedPart2Row1749Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1749

theorem checkedPart2Row1750Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1750 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1750 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1750Mark00]
  decide +kernel

theorem checkedPart2Row1750Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1750 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1750 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1750Mark01]
  decide +kernel

theorem checkedPart2Row1750Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1750 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1750 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1750Mark02]
  decide +kernel

theorem checkedPart2Row1750Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1750 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1750 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1750Mark03]
  decide +kernel

theorem checkedPart2Row1750Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1750 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1750 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1750Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1750 : indexedFinalGate seedPart2Row1750 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1750) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1750Mark00, checkedPart2Row1750Mark01, checkedPart2Row1750Mark02, checkedPart2Row1750Mark03, checkedPart2Row1750Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1750

theorem checkedPart2Row1751Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1751 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1751 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1751Mark00]
  decide +kernel

theorem checkedPart2Row1751Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1751 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1751 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1751Mark01]
  decide +kernel

theorem checkedPart2Row1751Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1751 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1751 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1751Mark02]
  decide +kernel

theorem checkedPart2Row1751Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1751 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1751 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1751Mark03]
  decide +kernel

theorem checkedPart2Row1751Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1751 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1751 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1751Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1751 : indexedFinalGate seedPart2Row1751 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1751) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1751Mark00, checkedPart2Row1751Mark01, checkedPart2Row1751Mark02, checkedPart2Row1751Mark03, checkedPart2Row1751Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1751

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
