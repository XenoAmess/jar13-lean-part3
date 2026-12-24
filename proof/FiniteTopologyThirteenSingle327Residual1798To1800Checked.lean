module

public import FiniteTopologyThirteenSingle327Residual1798To1800Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1798Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1798 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1798 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1798Mark00]
  decide +kernel

theorem checkedPart2Row1798Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1798 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1798 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1798Mark01]
  decide +kernel

theorem checkedPart2Row1798Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1798 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1798 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1798Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1798 : indexedFinalGate seedPart2Row1798 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1798) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1798Mark00, checkedPart2Row1798Mark01, checkedPart2Row1798Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1798

theorem checkedPart2Row1799Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1799 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1799 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1799Mark00]
  decide +kernel

theorem checkedPart2Row1799Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1799 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1799 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1799Mark01]
  decide +kernel

theorem checkedPart2Row1799Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1799 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1799 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1799Mark02]
  decide +kernel

theorem checkedPart2Row1799Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1799 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1799 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1799Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1799 : indexedFinalGate seedPart2Row1799 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1799) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1799Mark00, checkedPart2Row1799Mark01, checkedPart2Row1799Mark02, checkedPart2Row1799Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1799

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
