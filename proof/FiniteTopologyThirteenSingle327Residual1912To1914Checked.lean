module

public import FiniteTopologyThirteenSingle327Residual1912To1914Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1912Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1912 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1912 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1912Mark00]
  decide +kernel

theorem checkedPart2Row1912Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1912 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1912 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1912Mark01]
  decide +kernel

theorem checkedPart2Row1912Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1912 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1912 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1912Mark02]
  decide +kernel

theorem checkedPart2Row1912Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1912 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1912 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1912Mark03]
  decide +kernel

theorem checkedPart2Row1912Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1912 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1912 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1912Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1912 : indexedFinalGate seedPart2Row1912 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1912) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1912Mark00, checkedPart2Row1912Mark01, checkedPart2Row1912Mark02, checkedPart2Row1912Mark03, checkedPart2Row1912Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1912

theorem checkedPart2Row1913Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1913 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1913 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1913Mark00]
  decide +kernel

theorem checkedPart2Row1913Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1913 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1913 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1913Mark01]
  decide +kernel

theorem checkedPart2Row1913Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1913 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1913 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1913Mark02]
  decide +kernel

theorem checkedPart2Row1913Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1913 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1913 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1913Mark03]
  decide +kernel

theorem checkedPart2Row1913Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1913 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1913 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1913Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1913 : indexedFinalGate seedPart2Row1913 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1913) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1913Mark00, checkedPart2Row1913Mark01, checkedPart2Row1913Mark02, checkedPart2Row1913Mark03, checkedPart2Row1913Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1913

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
