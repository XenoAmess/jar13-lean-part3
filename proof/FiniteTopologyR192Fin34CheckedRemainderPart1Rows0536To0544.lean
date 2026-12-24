module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0536To0544
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0536Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0536 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0536 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0536Mark00]; decide +kernel

theorem checkedPart1Row0536Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0536 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0536 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0536Mark01]; decide +kernel

theorem checkedPart1Row0536Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0536 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0536 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0536Mark02]; decide +kernel

theorem checkedPart1Row0536Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0536 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0536 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0536Mark03]; decide +kernel

theorem checkedPart1Row0536Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0536 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0536 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0536Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0536 : indexedFinalGate seedPart1Row0536 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0536) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0536Mark00, checkedPart1Row0536Mark01, checkedPart1Row0536Mark02, checkedPart1Row0536Mark03, checkedPart1Row0536Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0536

theorem checkedPart1Row0537Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0537 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0537 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0537Mark00]; decide +kernel

theorem checkedPart1Row0537Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0537 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0537 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0537Mark01]; decide +kernel

theorem checkedPart1Row0537Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0537 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0537 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0537Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0537 : indexedFinalGate seedPart1Row0537 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0537) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0537Mark00, checkedPart1Row0537Mark01, checkedPart1Row0537Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0537

theorem checkedPart1Row0538Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0538 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0538 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0538Mark00]; decide +kernel

theorem checkedPart1Row0538Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0538 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0538 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0538Mark01]; decide +kernel

theorem checkedPart1Row0538Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0538 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0538 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0538Mark02]; decide +kernel

theorem checkedPart1Row0538Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0538 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0538 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0538Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0538 : indexedFinalGate seedPart1Row0538 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0538) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0538Mark00, checkedPart1Row0538Mark01, checkedPart1Row0538Mark02, checkedPart1Row0538Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0538

theorem checkedPart1Row0539Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0539 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0539 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0539Mark00]; decide +kernel

theorem checkedPart1Row0539Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0539 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0539 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0539Mark01]; decide +kernel

theorem checkedPart1Row0539Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0539 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0539 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0539Mark02]; decide +kernel

theorem checkedPart1Row0539Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0539 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0539 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0539Mark03]; decide +kernel

theorem checkedPart1Row0539Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0539 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0539 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0539Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0539 : indexedFinalGate seedPart1Row0539 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0539) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0539Mark00, checkedPart1Row0539Mark01, checkedPart1Row0539Mark02, checkedPart1Row0539Mark03, checkedPart1Row0539Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0539

theorem checkedPart1Row0540Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0540 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0540 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0540Mark00]; decide +kernel

theorem checkedPart1Row0540Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0540 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0540 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0540Mark01]; decide +kernel

theorem checkedPart1Row0540Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0540 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0540 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0540Mark02]; decide +kernel

theorem checkedPart1Row0540Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0540 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0540 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0540Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0540 : indexedFinalGate seedPart1Row0540 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0540) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0540Mark00, checkedPart1Row0540Mark01, checkedPart1Row0540Mark02, checkedPart1Row0540Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0540

theorem checkedPart1Row0541Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0541 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0541 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0541Mark00]; decide +kernel

theorem checkedPart1Row0541Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0541 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0541 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0541Mark01]; decide +kernel

theorem checkedPart1Row0541Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0541 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0541 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0541Mark02]; decide +kernel

theorem checkedPart1Row0541Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0541 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0541 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0541Mark03]; decide +kernel

theorem checkedPart1Row0541Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0541 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0541 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0541Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0541 : indexedFinalGate seedPart1Row0541 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0541) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0541Mark00, checkedPart1Row0541Mark01, checkedPart1Row0541Mark02, checkedPart1Row0541Mark03, checkedPart1Row0541Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0541

theorem checkedPart1Row0542Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0542 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0542 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0542Mark00]; decide +kernel

theorem checkedPart1Row0542Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0542 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0542 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0542Mark01]; decide +kernel

theorem checkedPart1Row0542Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0542 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0542 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0542Mark02]; decide +kernel

theorem checkedPart1Row0542Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0542 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0542 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0542Mark03]; decide +kernel

theorem checkedPart1Row0542Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0542 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0542 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0542Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0542 : indexedFinalGate seedPart1Row0542 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0542) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0542Mark00, checkedPart1Row0542Mark01, checkedPart1Row0542Mark02, checkedPart1Row0542Mark03, checkedPart1Row0542Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0542

theorem checkedPart1Row0543Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0543 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0543 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0543Mark00]; decide +kernel

theorem checkedPart1Row0543Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0543 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0543 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0543Mark01]; decide +kernel

theorem checkedPart1Row0543Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0543 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0543 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0543Mark02]; decide +kernel

theorem checkedPart1Row0543Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0543 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0543 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0543Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0543 : indexedFinalGate seedPart1Row0543 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0543) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0543Mark00, checkedPart1Row0543Mark01, checkedPart1Row0543Mark02, checkedPart1Row0543Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0543

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
