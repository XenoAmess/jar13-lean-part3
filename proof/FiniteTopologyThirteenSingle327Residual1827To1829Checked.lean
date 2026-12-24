module

public import FiniteTopologyThirteenSingle327Residual1827To1829Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1827Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1827 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1827 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1827Mark00]
  decide +kernel

theorem checkedPart2Row1827Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1827 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1827 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1827Mark01]
  decide +kernel

theorem checkedPart2Row1827Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1827 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1827 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1827Mark02]
  decide +kernel

theorem checkedPart2Row1827Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1827 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1827 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1827Mark03]
  decide +kernel

theorem checkedPart2Row1827Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1827 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1827 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1827Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1827 : indexedFinalGate seedPart2Row1827 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1827) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1827Mark00, checkedPart2Row1827Mark01, checkedPart2Row1827Mark02, checkedPart2Row1827Mark03, checkedPart2Row1827Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1827

theorem checkedPart2Row1828Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1828 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1828 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1828Mark00]
  decide +kernel

theorem checkedPart2Row1828Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1828 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1828 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1828Mark01]
  decide +kernel

theorem checkedPart2Row1828Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1828 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1828 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1828Mark02]
  decide +kernel

theorem checkedPart2Row1828Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1828 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1828 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1828Mark03]
  decide +kernel

theorem checkedPart2Row1828Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1828 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1828 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1828Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1828 : indexedFinalGate seedPart2Row1828 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1828) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1828Mark00, checkedPart2Row1828Mark01, checkedPart2Row1828Mark02, checkedPart2Row1828Mark03, checkedPart2Row1828Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1828

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
