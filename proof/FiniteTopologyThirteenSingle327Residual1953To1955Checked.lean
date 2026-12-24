module

public import FiniteTopologyThirteenSingle327Residual1953To1955Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1953Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1953 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1953 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1953Mark00]
  decide +kernel

theorem checkedPart2Row1953Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1953 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1953 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1953Mark01]
  decide +kernel

theorem checkedPart2Row1953Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1953 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1953 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1953Mark02]
  decide +kernel

theorem checkedPart2Row1953Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1953 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1953 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1953Mark03]
  decide +kernel

theorem checkedPart2Row1953Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1953 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1953 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1953Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1953 : indexedFinalGate seedPart2Row1953 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1953) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1953Mark00, checkedPart2Row1953Mark01, checkedPart2Row1953Mark02, checkedPart2Row1953Mark03, checkedPart2Row1953Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1953

theorem checkedPart2Row1954Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1954 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1954 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1954Mark00]
  decide +kernel

theorem checkedPart2Row1954Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1954 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1954 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1954Mark01]
  decide +kernel

theorem checkedPart2Row1954Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1954 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1954 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1954Mark02]
  decide +kernel

theorem checkedPart2Row1954Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1954 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1954 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1954Mark03]
  decide +kernel

theorem checkedPart2Row1954Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1954 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1954 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1954Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1954 : indexedFinalGate seedPart2Row1954 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1954) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1954Mark00, checkedPart2Row1954Mark01, checkedPart2Row1954Mark02, checkedPart2Row1954Mark03, checkedPart2Row1954Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1954

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
