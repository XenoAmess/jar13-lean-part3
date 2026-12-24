module

public import FiniteTopologyThirteenSingle327Residual1869To1872Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1869Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1869 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1869 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1869Mark00]
  decide +kernel

theorem checkedPart2Row1869Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1869 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1869 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1869Mark01]
  decide +kernel

theorem checkedPart2Row1869Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1869 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1869 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1869Mark02]
  decide +kernel

theorem checkedPart2Row1869Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1869 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1869 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1869Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1869 : indexedFinalGate seedPart2Row1869 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1869) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1869Mark00, checkedPart2Row1869Mark01, checkedPart2Row1869Mark02, checkedPart2Row1869Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1869

theorem checkedPart2Row1870Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1870 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1870 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1870Mark00]
  decide +kernel

theorem checkedPart2Row1870Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1870 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1870 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1870Mark01]
  decide +kernel

theorem checkedPart2Row1870Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1870 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1870 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1870Mark02]
  decide +kernel

theorem checkedPart2Row1870Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1870 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1870 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1870Mark03]
  decide +kernel

theorem checkedPart2Row1870Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1870 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1870 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1870Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1870 : indexedFinalGate seedPart2Row1870 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1870) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1870Mark00, checkedPart2Row1870Mark01, checkedPart2Row1870Mark02, checkedPart2Row1870Mark03, checkedPart2Row1870Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1870

theorem checkedPart2Row1871Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1871 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1871 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1871Mark00]
  decide +kernel

theorem checkedPart2Row1871Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1871 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1871 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1871Mark01]
  decide +kernel

theorem checkedPart2Row1871Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1871 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1871 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1871Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1871 : indexedFinalGate seedPart2Row1871 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1871) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1871Mark00, checkedPart2Row1871Mark01, checkedPart2Row1871Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1871

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
