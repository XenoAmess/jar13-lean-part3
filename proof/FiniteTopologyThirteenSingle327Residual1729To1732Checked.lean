module

public import FiniteTopologyThirteenSingle327Residual1729To1732Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1729Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1729 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1729 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1729Mark00]
  decide +kernel

theorem checkedPart2Row1729Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1729 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1729 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1729Mark01]
  decide +kernel

theorem checkedPart2Row1729Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1729 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1729 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1729Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1729 : indexedFinalGate seedPart2Row1729 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1729) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1729Mark00, checkedPart2Row1729Mark01, checkedPart2Row1729Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1729

theorem checkedPart2Row1730Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1730 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1730 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1730Mark00]
  decide +kernel

theorem checkedPart2Row1730Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1730 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1730 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1730Mark01]
  decide +kernel

theorem checkedPart2Row1730Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1730 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1730 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1730Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1730 : indexedFinalGate seedPart2Row1730 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1730) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1730Mark00, checkedPart2Row1730Mark01, checkedPart2Row1730Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1730

theorem checkedPart2Row1731Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1731 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1731 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1731Mark00]
  decide +kernel

theorem checkedPart2Row1731Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1731 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1731 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1731Mark01]
  decide +kernel

theorem checkedPart2Row1731Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1731 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1731 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1731Mark02]
  decide +kernel

theorem checkedPart2Row1731Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1731 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1731 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1731Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1731 : indexedFinalGate seedPart2Row1731 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1731) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1731Mark00, checkedPart2Row1731Mark01, checkedPart2Row1731Mark02, checkedPart2Row1731Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1731

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
