module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0536To0544
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0536Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0536 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0536 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0536Mark00]; decide +kernel

theorem checkedPart2Row0536Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0536 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0536 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0536Mark01]; decide +kernel

theorem checkedPart2Row0536Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0536 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0536 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0536Mark02]; decide +kernel

theorem checkedPart2Row0536Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0536 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0536 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0536Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0536 : indexedFinalGate seedPart2Row0536 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0536) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0536Mark00, checkedPart2Row0536Mark01, checkedPart2Row0536Mark02, checkedPart2Row0536Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0536

theorem checkedPart2Row0537Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0537 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0537 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0537Mark00]; decide +kernel

theorem checkedPart2Row0537Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0537 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0537 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0537Mark01]; decide +kernel

theorem checkedPart2Row0537Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0537 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0537 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0537Mark02]; decide +kernel

theorem checkedPart2Row0537Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0537 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0537 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0537Mark03]; decide +kernel

theorem checkedPart2Row0537Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0537 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0537 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0537Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0537 : indexedFinalGate seedPart2Row0537 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0537) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0537Mark00, checkedPart2Row0537Mark01, checkedPart2Row0537Mark02, checkedPart2Row0537Mark03, checkedPart2Row0537Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0537

theorem checkedPart2Row0538Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0538 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0538 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0538Mark00]; decide +kernel

theorem checkedPart2Row0538Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0538 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0538 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0538Mark01]; decide +kernel

theorem checkedPart2Row0538Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0538 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0538 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0538Mark02]; decide +kernel

theorem checkedPart2Row0538Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0538 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0538 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0538Mark03]; decide +kernel

theorem checkedPart2Row0538Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0538 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0538 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0538Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0538 : indexedFinalGate seedPart2Row0538 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0538) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0538Mark00, checkedPart2Row0538Mark01, checkedPart2Row0538Mark02, checkedPart2Row0538Mark03, checkedPart2Row0538Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0538

theorem checkedPart2Row0539Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0539 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0539 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0539Mark00]; decide +kernel

theorem checkedPart2Row0539Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0539 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0539 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0539Mark01]; decide +kernel

theorem checkedPart2Row0539Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0539 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0539 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0539Mark02]; decide +kernel

theorem checkedPart2Row0539Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0539 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0539 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0539Mark03]; decide +kernel

theorem checkedPart2Row0539Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0539 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0539 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0539Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0539 : indexedFinalGate seedPart2Row0539 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0539) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0539Mark00, checkedPart2Row0539Mark01, checkedPart2Row0539Mark02, checkedPart2Row0539Mark03, checkedPart2Row0539Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0539

theorem checkedPart2Row0540Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0540 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0540 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0540Mark00]; decide +kernel

theorem checkedPart2Row0540Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0540 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0540 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0540Mark01]; decide +kernel

theorem checkedPart2Row0540Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0540 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0540 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0540Mark02]; decide +kernel

theorem checkedPart2Row0540Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0540 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0540 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0540Mark03]; decide +kernel

theorem checkedPart2Row0540Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0540 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0540 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0540Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0540 : indexedFinalGate seedPart2Row0540 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0540) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0540Mark00, checkedPart2Row0540Mark01, checkedPart2Row0540Mark02, checkedPart2Row0540Mark03, checkedPart2Row0540Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0540

theorem checkedPart2Row0541Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0541 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0541 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0541Mark00]; decide +kernel

theorem checkedPart2Row0541Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0541 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0541 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0541Mark01]; decide +kernel

theorem checkedPart2Row0541Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0541 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0541 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0541Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0541 : indexedFinalGate seedPart2Row0541 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0541) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0541Mark00, checkedPart2Row0541Mark01, checkedPart2Row0541Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0541

theorem checkedPart2Row0542Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0542 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0542 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0542Mark00]; decide +kernel

theorem checkedPart2Row0542Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0542 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0542 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0542Mark01]; decide +kernel

theorem checkedPart2Row0542Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0542 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0542 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0542Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0542 : indexedFinalGate seedPart2Row0542 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0542) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0542Mark00, checkedPart2Row0542Mark01, checkedPart2Row0542Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0542

theorem checkedPart2Row0543Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0543 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0543 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0543Mark00]; decide +kernel

theorem checkedPart2Row0543Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0543 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0543 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0543Mark01]; decide +kernel

theorem checkedPart2Row0543Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0543 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0543 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0543Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0543 : indexedFinalGate seedPart2Row0543 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0543) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0543Mark00, checkedPart2Row0543Mark01, checkedPart2Row0543Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0543

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
