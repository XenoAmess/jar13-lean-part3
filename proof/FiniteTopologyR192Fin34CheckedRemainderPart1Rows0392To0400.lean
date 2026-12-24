module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0392To0400
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0392Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0392 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0392 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0392Mark00]; decide +kernel

theorem checkedPart1Row0392Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0392 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0392 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0392Mark01]; decide +kernel

theorem checkedPart1Row0392Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0392 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0392 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0392Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0392 : indexedFinalGate seedPart1Row0392 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0392) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0392Mark00, checkedPart1Row0392Mark01, checkedPart1Row0392Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0392

theorem checkedPart1Row0393Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0393 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0393 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0393Mark00]; decide +kernel

theorem checkedPart1Row0393Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0393 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0393 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0393Mark01]; decide +kernel

theorem checkedPart1Row0393Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0393 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0393 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0393Mark02]; decide +kernel

theorem checkedPart1Row0393Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0393 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0393 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0393Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0393 : indexedFinalGate seedPart1Row0393 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0393) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0393Mark00, checkedPart1Row0393Mark01, checkedPart1Row0393Mark02, checkedPart1Row0393Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0393

theorem checkedPart1Row0394Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0394 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0394 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0394Mark00]; decide +kernel

theorem checkedPart1Row0394Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0394 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0394 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0394Mark01]; decide +kernel

theorem checkedPart1Row0394Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0394 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0394 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0394Mark02]; decide +kernel

theorem checkedPart1Row0394Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0394 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0394 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0394Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0394 : indexedFinalGate seedPart1Row0394 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0394) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0394Mark00, checkedPart1Row0394Mark01, checkedPart1Row0394Mark02, checkedPart1Row0394Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0394

theorem checkedPart1Row0395Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0395 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0395 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0395Mark00]; decide +kernel

theorem checkedPart1Row0395Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0395 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0395 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0395Mark01]; decide +kernel

theorem checkedPart1Row0395Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0395 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0395 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0395Mark02]; decide +kernel

theorem checkedPart1Row0395Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0395 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0395 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0395Mark03]; decide +kernel

theorem checkedPart1Row0395Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0395 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0395 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0395Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0395 : indexedFinalGate seedPart1Row0395 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0395) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0395Mark00, checkedPart1Row0395Mark01, checkedPart1Row0395Mark02, checkedPart1Row0395Mark03, checkedPart1Row0395Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0395

theorem checkedPart1Row0396Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0396 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0396 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0396Mark00]; decide +kernel

theorem checkedPart1Row0396Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0396 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0396 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0396Mark01]; decide +kernel

theorem checkedPart1Row0396Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0396 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0396 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0396Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0396 : indexedFinalGate seedPart1Row0396 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0396) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0396Mark00, checkedPart1Row0396Mark01, checkedPart1Row0396Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0396

theorem checkedPart1Row0397Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0397 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0397 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0397Mark00]; decide +kernel

theorem checkedPart1Row0397Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0397 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0397 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0397Mark01]; decide +kernel

theorem checkedPart1Row0397Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0397 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0397 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0397Mark02]; decide +kernel

theorem checkedPart1Row0397Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0397 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0397 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0397Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0397 : indexedFinalGate seedPart1Row0397 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0397) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0397Mark00, checkedPart1Row0397Mark01, checkedPart1Row0397Mark02, checkedPart1Row0397Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0397

theorem checkedPart1Row0398Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0398 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0398 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0398Mark00]; decide +kernel

theorem checkedPart1Row0398Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0398 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0398 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0398Mark01]; decide +kernel

theorem checkedPart1Row0398Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0398 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0398 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0398Mark02]; decide +kernel

theorem checkedPart1Row0398Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0398 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0398 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0398Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0398 : indexedFinalGate seedPart1Row0398 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0398) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0398Mark00, checkedPart1Row0398Mark01, checkedPart1Row0398Mark02, checkedPart1Row0398Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0398

theorem checkedPart1Row0399Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0399 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0399 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0399Mark00]; decide +kernel

theorem checkedPart1Row0399Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0399 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0399 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0399Mark01]; decide +kernel

theorem checkedPart1Row0399Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0399 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0399 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0399Mark02]; decide +kernel

theorem checkedPart1Row0399Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0399 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0399 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0399Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0399 : indexedFinalGate seedPart1Row0399 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0399) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0399Mark00, checkedPart1Row0399Mark01, checkedPart1Row0399Mark02, checkedPart1Row0399Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0399

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
