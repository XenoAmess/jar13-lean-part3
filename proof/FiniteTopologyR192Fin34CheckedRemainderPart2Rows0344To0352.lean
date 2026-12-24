module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0344To0352
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0344Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0344 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0344 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0344Mark00]; decide +kernel

theorem checkedPart2Row0344Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0344 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0344 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0344Mark01]; decide +kernel

theorem checkedPart2Row0344Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0344 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0344 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0344Mark02]; decide +kernel

theorem checkedPart2Row0344Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0344 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0344 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0344Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0344 : indexedFinalGate seedPart2Row0344 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0344) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0344Mark00, checkedPart2Row0344Mark01, checkedPart2Row0344Mark02, checkedPart2Row0344Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0344

theorem checkedPart2Row0345Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0345 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0345 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0345Mark00]; decide +kernel

theorem checkedPart2Row0345Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0345 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0345 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0345Mark01]; decide +kernel

theorem checkedPart2Row0345Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0345 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0345 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0345Mark02]; decide +kernel

theorem checkedPart2Row0345Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0345 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0345 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0345Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0345 : indexedFinalGate seedPart2Row0345 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0345) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0345Mark00, checkedPart2Row0345Mark01, checkedPart2Row0345Mark02, checkedPart2Row0345Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0345

theorem checkedPart2Row0346Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0346 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0346 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0346Mark00]; decide +kernel

theorem checkedPart2Row0346Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0346 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0346 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0346Mark01]; decide +kernel

theorem checkedPart2Row0346Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0346 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0346 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0346Mark02]; decide +kernel

theorem checkedPart2Row0346Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0346 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0346 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0346Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0346 : indexedFinalGate seedPart2Row0346 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0346) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0346Mark00, checkedPart2Row0346Mark01, checkedPart2Row0346Mark02, checkedPart2Row0346Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0346

theorem checkedPart2Row0347Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0347 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0347 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0347Mark00]; decide +kernel

theorem checkedPart2Row0347Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0347 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0347 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0347Mark01]; decide +kernel

theorem checkedPart2Row0347Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0347 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0347 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0347Mark02]; decide +kernel

theorem checkedPart2Row0347Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0347 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0347 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0347Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0347 : indexedFinalGate seedPart2Row0347 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0347) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0347Mark00, checkedPart2Row0347Mark01, checkedPart2Row0347Mark02, checkedPart2Row0347Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0347

theorem checkedPart2Row0348Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0348 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0348 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0348Mark00]; decide +kernel

theorem checkedPart2Row0348Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0348 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0348 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0348Mark01]; decide +kernel

theorem checkedPart2Row0348Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0348 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0348 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0348Mark02]; decide +kernel

theorem checkedPart2Row0348Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0348 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0348 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0348Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0348 : indexedFinalGate seedPart2Row0348 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0348) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0348Mark00, checkedPart2Row0348Mark01, checkedPart2Row0348Mark02, checkedPart2Row0348Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0348

theorem checkedPart2Row0349Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0349 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0349 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0349Mark00]; decide +kernel

theorem checkedPart2Row0349Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0349 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0349 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0349Mark01]; decide +kernel

theorem checkedPart2Row0349Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0349 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0349 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0349Mark02]; decide +kernel

theorem checkedPart2Row0349Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0349 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0349 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0349Mark03]; decide +kernel

theorem checkedPart2Row0349Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0349 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0349 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0349Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0349 : indexedFinalGate seedPart2Row0349 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0349) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0349Mark00, checkedPart2Row0349Mark01, checkedPart2Row0349Mark02, checkedPart2Row0349Mark03, checkedPart2Row0349Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0349

theorem checkedPart2Row0350Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0350 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0350 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0350Mark00]; decide +kernel

theorem checkedPart2Row0350Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0350 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0350 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0350Mark01]; decide +kernel

theorem checkedPart2Row0350Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0350 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0350 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0350Mark02]; decide +kernel

theorem checkedPart2Row0350Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0350 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0350 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0350Mark03]; decide +kernel

theorem checkedPart2Row0350Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0350 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0350 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0350Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0350 : indexedFinalGate seedPart2Row0350 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0350) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0350Mark00, checkedPart2Row0350Mark01, checkedPart2Row0350Mark02, checkedPart2Row0350Mark03, checkedPart2Row0350Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0350

theorem checkedPart2Row0351Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0351 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0351 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0351Mark00]; decide +kernel

theorem checkedPart2Row0351Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0351 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0351 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0351Mark01]; decide +kernel

theorem checkedPart2Row0351Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0351 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0351 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0351Mark02]; decide +kernel

theorem checkedPart2Row0351Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0351 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0351 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0351Mark03]; decide +kernel

theorem checkedPart2Row0351Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0351 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0351 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0351Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0351 : indexedFinalGate seedPart2Row0351 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0351) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0351Mark00, checkedPart2Row0351Mark01, checkedPart2Row0351Mark02, checkedPart2Row0351Mark03, checkedPart2Row0351Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0351

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
