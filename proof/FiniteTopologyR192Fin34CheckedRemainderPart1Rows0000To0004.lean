module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0000To0004
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0000Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0000 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0000 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0000Mark00]; decide +kernel

theorem checkedPart1Row0000Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0000 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0000 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0000Mark01]; decide +kernel

theorem checkedPart1Row0000Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0000 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0000 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0000Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0000 : indexedFinalGate seedPart1Row0000 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0000) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0000Mark00, checkedPart1Row0000Mark01, checkedPart1Row0000Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0000

theorem checkedPart1Row0001Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0001 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0001 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0001Mark00]; decide +kernel

theorem checkedPart1Row0001Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0001 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0001 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0001Mark01]; decide +kernel

theorem checkedPart1Row0001Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0001 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0001 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0001Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0001 : indexedFinalGate seedPart1Row0001 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0001) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0001Mark00, checkedPart1Row0001Mark01, checkedPart1Row0001Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0001

theorem checkedPart1Row0002Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0002 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0002 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0002Mark00]; decide +kernel

theorem checkedPart1Row0002Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0002 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0002 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0002Mark01]; decide +kernel

theorem checkedPart1Row0002Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0002 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0002 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0002Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0002 : indexedFinalGate seedPart1Row0002 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0002) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0002Mark00, checkedPart1Row0002Mark01, checkedPart1Row0002Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0002

theorem checkedPart1Row0003Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0003 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0003 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0003Mark00]; decide +kernel

theorem checkedPart1Row0003Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0003 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0003 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0003Mark01]; decide +kernel

theorem checkedPart1Row0003Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0003 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0003 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0003Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0003 : indexedFinalGate seedPart1Row0003 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0003) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0003Mark00, checkedPart1Row0003Mark01, checkedPart1Row0003Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0003

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
