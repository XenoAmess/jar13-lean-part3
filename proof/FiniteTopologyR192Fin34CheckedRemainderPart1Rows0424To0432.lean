module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0424To0432
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0424Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0424 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0424 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0424Mark00]; decide +kernel

theorem checkedPart1Row0424Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0424 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0424 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0424Mark01]; decide +kernel

theorem checkedPart1Row0424Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0424 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0424 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0424Mark02]; decide +kernel

theorem checkedPart1Row0424Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0424 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0424 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0424Mark03]; decide +kernel

theorem checkedPart1Row0424Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0424 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0424 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0424Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0424 : indexedFinalGate seedPart1Row0424 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0424) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0424Mark00, checkedPart1Row0424Mark01, checkedPart1Row0424Mark02, checkedPart1Row0424Mark03, checkedPart1Row0424Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0424

theorem checkedPart1Row0425Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0425 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0425 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0425Mark00]; decide +kernel

theorem checkedPart1Row0425Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0425 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0425 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0425Mark01]; decide +kernel

theorem checkedPart1Row0425Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0425 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0425 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0425Mark02]; decide +kernel

theorem checkedPart1Row0425Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0425 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0425 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0425Mark03]; decide +kernel

theorem checkedPart1Row0425Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0425 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0425 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0425Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0425 : indexedFinalGate seedPart1Row0425 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0425) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0425Mark00, checkedPart1Row0425Mark01, checkedPart1Row0425Mark02, checkedPart1Row0425Mark03, checkedPart1Row0425Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0425

theorem checkedPart1Row0426Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0426 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0426 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0426Mark00]; decide +kernel

theorem checkedPart1Row0426Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0426 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0426 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0426Mark01]; decide +kernel

theorem checkedPart1Row0426Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0426 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0426 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0426Mark02]; decide +kernel

theorem checkedPart1Row0426Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0426 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0426 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0426Mark03]; decide +kernel

theorem checkedPart1Row0426Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0426 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0426 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0426Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0426 : indexedFinalGate seedPart1Row0426 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0426) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0426Mark00, checkedPart1Row0426Mark01, checkedPart1Row0426Mark02, checkedPart1Row0426Mark03, checkedPart1Row0426Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0426

theorem checkedPart1Row0427Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0427 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0427 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0427Mark00]; decide +kernel

theorem checkedPart1Row0427Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0427 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0427 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0427Mark01]; decide +kernel

theorem checkedPart1Row0427Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0427 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0427 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0427Mark02]; decide +kernel

theorem checkedPart1Row0427Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0427 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0427 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0427Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0427 : indexedFinalGate seedPart1Row0427 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0427) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0427Mark00, checkedPart1Row0427Mark01, checkedPart1Row0427Mark02, checkedPart1Row0427Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0427

theorem checkedPart1Row0428Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0428 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0428 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0428Mark00]; decide +kernel

theorem checkedPart1Row0428Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0428 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0428 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0428Mark01]; decide +kernel

theorem checkedPart1Row0428Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0428 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0428 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0428Mark02]; decide +kernel

theorem checkedPart1Row0428Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0428 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0428 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0428Mark03]; decide +kernel

theorem checkedPart1Row0428Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0428 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0428 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0428Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0428 : indexedFinalGate seedPart1Row0428 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0428) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0428Mark00, checkedPart1Row0428Mark01, checkedPart1Row0428Mark02, checkedPart1Row0428Mark03, checkedPart1Row0428Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0428

theorem checkedPart1Row0429Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0429 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0429 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0429Mark00]; decide +kernel

theorem checkedPart1Row0429Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0429 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0429 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0429Mark01]; decide +kernel

theorem checkedPart1Row0429Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0429 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0429 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0429Mark02]; decide +kernel

theorem checkedPart1Row0429Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0429 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0429 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0429Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0429 : indexedFinalGate seedPart1Row0429 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0429) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0429Mark00, checkedPart1Row0429Mark01, checkedPart1Row0429Mark02, checkedPart1Row0429Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0429

theorem checkedPart1Row0430Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0430 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0430 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0430Mark00]; decide +kernel

theorem checkedPart1Row0430Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0430 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0430 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0430Mark01]; decide +kernel

theorem checkedPart1Row0430Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0430 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0430 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0430Mark02]; decide +kernel

theorem checkedPart1Row0430Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0430 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0430 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0430Mark03]; decide +kernel

theorem checkedPart1Row0430Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0430 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0430 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0430Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0430 : indexedFinalGate seedPart1Row0430 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0430) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0430Mark00, checkedPart1Row0430Mark01, checkedPart1Row0430Mark02, checkedPart1Row0430Mark03, checkedPart1Row0430Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0430

theorem checkedPart1Row0431Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0431 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0431 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0431Mark00]; decide +kernel

theorem checkedPart1Row0431Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0431 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0431 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0431Mark01]; decide +kernel

theorem checkedPart1Row0431Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0431 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0431 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0431Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0431 : indexedFinalGate seedPart1Row0431 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0431) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0431Mark00, checkedPart1Row0431Mark01, checkedPart1Row0431Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0431

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
