module

public import FiniteTopologyThirteenSingle327Residual1704To1706Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1704Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1704 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1704 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1704Mark00]
  decide +kernel

theorem checkedPart2Row1704Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1704 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1704 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1704Mark01]
  decide +kernel

theorem checkedPart2Row1704Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1704 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1704 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1704Mark02]
  decide +kernel

theorem checkedPart2Row1704Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1704 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1704 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1704Mark03]
  decide +kernel

theorem checkedPart2Row1704Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1704 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1704 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1704Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1704 : indexedFinalGate seedPart2Row1704 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1704) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1704Mark00, checkedPart2Row1704Mark01, checkedPart2Row1704Mark02, checkedPart2Row1704Mark03, checkedPart2Row1704Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1704

theorem checkedPart2Row1705Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1705 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1705 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1705Mark00]
  decide +kernel

theorem checkedPart2Row1705Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1705 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1705 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1705Mark01]
  decide +kernel

theorem checkedPart2Row1705Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1705 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1705 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1705Mark02]
  decide +kernel

theorem checkedPart2Row1705Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1705 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1705 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1705Mark03]
  decide +kernel

theorem checkedPart2Row1705Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1705 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1705 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1705Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1705 : indexedFinalGate seedPart2Row1705 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1705) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1705Mark00, checkedPart2Row1705Mark01, checkedPart2Row1705Mark02, checkedPart2Row1705Mark03, checkedPart2Row1705Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1705

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
