module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0528To0536
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0528Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0528 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0528 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0528Mark00]; decide +kernel

theorem checkedPart1Row0528Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0528 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0528 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0528Mark01]; decide +kernel

theorem checkedPart1Row0528Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0528 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0528 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0528Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0528 : indexedFinalGate seedPart1Row0528 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0528) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0528Mark00, checkedPart1Row0528Mark01, checkedPart1Row0528Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0528

theorem checkedPart1Row0529Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0529 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0529 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0529Mark00]; decide +kernel

theorem checkedPart1Row0529Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0529 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0529 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0529Mark01]; decide +kernel

theorem checkedPart1Row0529Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0529 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0529 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0529Mark02]; decide +kernel

theorem checkedPart1Row0529Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0529 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0529 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0529Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0529 : indexedFinalGate seedPart1Row0529 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0529) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0529Mark00, checkedPart1Row0529Mark01, checkedPart1Row0529Mark02, checkedPart1Row0529Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0529

theorem checkedPart1Row0530Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0530 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0530 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0530Mark00]; decide +kernel

theorem checkedPart1Row0530Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0530 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0530 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0530Mark01]; decide +kernel

theorem checkedPart1Row0530Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0530 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0530 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0530Mark02]; decide +kernel

theorem checkedPart1Row0530Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0530 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0530 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0530Mark03]; decide +kernel

theorem checkedPart1Row0530Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0530 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0530 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0530Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0530 : indexedFinalGate seedPart1Row0530 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0530) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0530Mark00, checkedPart1Row0530Mark01, checkedPart1Row0530Mark02, checkedPart1Row0530Mark03, checkedPart1Row0530Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0530

theorem checkedPart1Row0531Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0531 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0531 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0531Mark00]; decide +kernel

theorem checkedPart1Row0531Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0531 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0531 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0531Mark01]; decide +kernel

theorem checkedPart1Row0531Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0531 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0531 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0531Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0531 : indexedFinalGate seedPart1Row0531 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0531) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0531Mark00, checkedPart1Row0531Mark01, checkedPart1Row0531Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0531

theorem checkedPart1Row0532Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0532 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0532 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0532Mark00]; decide +kernel

theorem checkedPart1Row0532Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0532 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0532 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0532Mark01]; decide +kernel

theorem checkedPart1Row0532Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0532 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0532 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0532Mark02]; decide +kernel

theorem checkedPart1Row0532Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0532 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0532 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0532Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0532 : indexedFinalGate seedPart1Row0532 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0532) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0532Mark00, checkedPart1Row0532Mark01, checkedPart1Row0532Mark02, checkedPart1Row0532Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0532

theorem checkedPart1Row0533Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0533 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0533 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0533Mark00]; decide +kernel

theorem checkedPart1Row0533Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0533 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0533 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0533Mark01]; decide +kernel

theorem checkedPart1Row0533Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0533 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0533 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0533Mark02]; decide +kernel

theorem checkedPart1Row0533Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0533 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0533 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0533Mark03]; decide +kernel

theorem checkedPart1Row0533Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0533 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0533 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0533Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0533 : indexedFinalGate seedPart1Row0533 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0533) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0533Mark00, checkedPart1Row0533Mark01, checkedPart1Row0533Mark02, checkedPart1Row0533Mark03, checkedPart1Row0533Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0533

theorem checkedPart1Row0534Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0534 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0534 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0534Mark00]; decide +kernel

theorem checkedPart1Row0534Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0534 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0534 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0534Mark01]; decide +kernel

theorem checkedPart1Row0534Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0534 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0534 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0534Mark02]; decide +kernel

theorem checkedPart1Row0534Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0534 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0534 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0534Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0534 : indexedFinalGate seedPart1Row0534 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0534) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0534Mark00, checkedPart1Row0534Mark01, checkedPart1Row0534Mark02, checkedPart1Row0534Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0534

theorem checkedPart1Row0535Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0535 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0535 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0535Mark00]; decide +kernel

theorem checkedPart1Row0535Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0535 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0535 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0535Mark01]; decide +kernel

theorem checkedPart1Row0535Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0535 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0535 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0535Mark02]; decide +kernel

theorem checkedPart1Row0535Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0535 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0535 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0535Mark03]; decide +kernel

theorem checkedPart1Row0535Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0535 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0535 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0535Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0535 : indexedFinalGate seedPart1Row0535 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0535) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0535Mark00, checkedPart1Row0535Mark01, checkedPart1Row0535Mark02, checkedPart1Row0535Mark03, checkedPart1Row0535Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0535

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
