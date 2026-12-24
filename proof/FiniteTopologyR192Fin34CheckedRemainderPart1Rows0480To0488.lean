module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0480To0488
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0480Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0480 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0480 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0480Mark00]; decide +kernel

theorem checkedPart1Row0480Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0480 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0480 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0480Mark01]; decide +kernel

theorem checkedPart1Row0480Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0480 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0480 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0480Mark02]; decide +kernel

theorem checkedPart1Row0480Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0480 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0480 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0480Mark03]; decide +kernel

theorem checkedPart1Row0480Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0480 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0480 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0480Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0480 : indexedFinalGate seedPart1Row0480 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0480) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0480Mark00, checkedPart1Row0480Mark01, checkedPart1Row0480Mark02, checkedPart1Row0480Mark03, checkedPart1Row0480Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0480

theorem checkedPart1Row0481Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0481 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0481 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0481Mark00]; decide +kernel

theorem checkedPart1Row0481Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0481 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0481 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0481Mark01]; decide +kernel

theorem checkedPart1Row0481Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0481 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0481 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0481Mark02]; decide +kernel

theorem checkedPart1Row0481Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0481 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0481 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0481Mark03]; decide +kernel

theorem checkedPart1Row0481Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0481 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0481 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0481Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0481 : indexedFinalGate seedPart1Row0481 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0481) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0481Mark00, checkedPart1Row0481Mark01, checkedPart1Row0481Mark02, checkedPart1Row0481Mark03, checkedPart1Row0481Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0481

theorem checkedPart1Row0482Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0482 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0482 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0482Mark00]; decide +kernel

theorem checkedPart1Row0482Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0482 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0482 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0482Mark01]; decide +kernel

theorem checkedPart1Row0482Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0482 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0482 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0482Mark02]; decide +kernel

theorem checkedPart1Row0482Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0482 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0482 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0482Mark03]; decide +kernel

theorem checkedPart1Row0482Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0482 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0482 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0482Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0482 : indexedFinalGate seedPart1Row0482 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0482) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0482Mark00, checkedPart1Row0482Mark01, checkedPart1Row0482Mark02, checkedPart1Row0482Mark03, checkedPart1Row0482Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0482

theorem checkedPart1Row0483Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0483 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0483 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0483Mark00]; decide +kernel

theorem checkedPart1Row0483Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0483 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0483 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0483Mark01]; decide +kernel

theorem checkedPart1Row0483Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0483 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0483 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0483Mark02]; decide +kernel

theorem checkedPart1Row0483Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0483 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0483 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0483Mark03]; decide +kernel

theorem checkedPart1Row0483Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0483 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0483 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0483Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0483 : indexedFinalGate seedPart1Row0483 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0483) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0483Mark00, checkedPart1Row0483Mark01, checkedPart1Row0483Mark02, checkedPart1Row0483Mark03, checkedPart1Row0483Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0483

theorem checkedPart1Row0484Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0484 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0484 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0484Mark00]; decide +kernel

theorem checkedPart1Row0484Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0484 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0484 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0484Mark01]; decide +kernel

theorem checkedPart1Row0484Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0484 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0484 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0484Mark02]; decide +kernel

theorem checkedPart1Row0484Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0484 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0484 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0484Mark03]; decide +kernel

theorem checkedPart1Row0484Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0484 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0484 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0484Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0484 : indexedFinalGate seedPart1Row0484 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0484) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0484Mark00, checkedPart1Row0484Mark01, checkedPart1Row0484Mark02, checkedPart1Row0484Mark03, checkedPart1Row0484Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0484

theorem checkedPart1Row0485Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0485 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0485 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0485Mark00]; decide +kernel

theorem checkedPart1Row0485Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0485 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0485 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0485Mark01]; decide +kernel

theorem checkedPart1Row0485Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0485 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0485 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0485Mark02]; decide +kernel

theorem checkedPart1Row0485Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0485 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0485 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0485Mark03]; decide +kernel

theorem checkedPart1Row0485Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0485 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0485 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0485Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0485 : indexedFinalGate seedPart1Row0485 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0485) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0485Mark00, checkedPart1Row0485Mark01, checkedPart1Row0485Mark02, checkedPart1Row0485Mark03, checkedPart1Row0485Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0485

theorem checkedPart1Row0486Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0486 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0486 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0486Mark00]; decide +kernel

theorem checkedPart1Row0486Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0486 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0486 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0486Mark01]; decide +kernel

theorem checkedPart1Row0486Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0486 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0486 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0486Mark02]; decide +kernel

theorem checkedPart1Row0486Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0486 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0486 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0486Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0486 : indexedFinalGate seedPart1Row0486 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0486) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0486Mark00, checkedPart1Row0486Mark01, checkedPart1Row0486Mark02, checkedPart1Row0486Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0486

theorem checkedPart1Row0487Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0487 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0487 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0487Mark00]; decide +kernel

theorem checkedPart1Row0487Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0487 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0487 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0487Mark01]; decide +kernel

theorem checkedPart1Row0487Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0487 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0487 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0487Mark02]; decide +kernel

theorem checkedPart1Row0487Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0487 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0487 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0487Mark03]; decide +kernel

theorem checkedPart1Row0487Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0487 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0487 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0487Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0487 : indexedFinalGate seedPart1Row0487 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0487) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0487Mark00, checkedPart1Row0487Mark01, checkedPart1Row0487Mark02, checkedPart1Row0487Mark03, checkedPart1Row0487Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0487

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
