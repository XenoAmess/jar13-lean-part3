module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0488To0496
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0488Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0488 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0488 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0488Mark00]; decide +kernel

theorem checkedPart2Row0488Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0488 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0488 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0488Mark01]; decide +kernel

theorem checkedPart2Row0488Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0488 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0488 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0488Mark02]; decide +kernel

theorem checkedPart2Row0488Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0488 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0488 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0488Mark03]; decide +kernel

theorem checkedPart2Row0488Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0488 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0488 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0488Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0488 : indexedFinalGate seedPart2Row0488 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0488) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0488Mark00, checkedPart2Row0488Mark01, checkedPart2Row0488Mark02, checkedPart2Row0488Mark03, checkedPart2Row0488Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0488

theorem checkedPart2Row0489Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0489 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0489 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0489Mark00]; decide +kernel

theorem checkedPart2Row0489Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0489 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0489 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0489Mark01]; decide +kernel

theorem checkedPart2Row0489Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0489 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0489 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0489Mark02]; decide +kernel

theorem checkedPart2Row0489Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0489 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0489 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0489Mark03]; decide +kernel

theorem checkedPart2Row0489Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0489 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0489 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0489Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0489 : indexedFinalGate seedPart2Row0489 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0489) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0489Mark00, checkedPart2Row0489Mark01, checkedPart2Row0489Mark02, checkedPart2Row0489Mark03, checkedPart2Row0489Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0489

theorem checkedPart2Row0490Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0490 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0490 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0490Mark00]; decide +kernel

theorem checkedPart2Row0490Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0490 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0490 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0490Mark01]; decide +kernel

theorem checkedPart2Row0490Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0490 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0490 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0490Mark02]; decide +kernel

theorem checkedPart2Row0490Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0490 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0490 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0490Mark03]; decide +kernel

theorem checkedPart2Row0490Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0490 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0490 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0490Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0490 : indexedFinalGate seedPart2Row0490 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0490) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0490Mark00, checkedPart2Row0490Mark01, checkedPart2Row0490Mark02, checkedPart2Row0490Mark03, checkedPart2Row0490Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0490

theorem checkedPart2Row0491Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0491 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0491 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0491Mark00]; decide +kernel

theorem checkedPart2Row0491Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0491 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0491 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0491Mark01]; decide +kernel

theorem checkedPart2Row0491Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0491 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0491 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0491Mark02]; decide +kernel

theorem checkedPart2Row0491Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0491 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0491 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0491Mark03]; decide +kernel

theorem checkedPart2Row0491Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0491 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0491 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0491Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0491 : indexedFinalGate seedPart2Row0491 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0491) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0491Mark00, checkedPart2Row0491Mark01, checkedPart2Row0491Mark02, checkedPart2Row0491Mark03, checkedPart2Row0491Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0491

theorem checkedPart2Row0492Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0492 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0492 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0492Mark00]; decide +kernel

theorem checkedPart2Row0492Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0492 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0492 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0492Mark01]; decide +kernel

theorem checkedPart2Row0492Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0492 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0492 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0492Mark02]; decide +kernel

theorem checkedPart2Row0492Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0492 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0492 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0492Mark03]; decide +kernel

theorem checkedPart2Row0492Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0492 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0492 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0492Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0492 : indexedFinalGate seedPart2Row0492 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0492) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0492Mark00, checkedPart2Row0492Mark01, checkedPart2Row0492Mark02, checkedPart2Row0492Mark03, checkedPart2Row0492Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0492

theorem checkedPart2Row0493Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0493 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0493 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0493Mark00]; decide +kernel

theorem checkedPart2Row0493Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0493 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0493 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0493Mark01]; decide +kernel

theorem checkedPart2Row0493Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0493 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0493 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0493Mark02]; decide +kernel

theorem checkedPart2Row0493Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0493 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0493 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0493Mark03]; decide +kernel

theorem checkedPart2Row0493Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0493 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0493 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0493Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0493 : indexedFinalGate seedPart2Row0493 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0493) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0493Mark00, checkedPart2Row0493Mark01, checkedPart2Row0493Mark02, checkedPart2Row0493Mark03, checkedPart2Row0493Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0493

theorem checkedPart2Row0494Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0494 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0494 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0494Mark00]; decide +kernel

theorem checkedPart2Row0494Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0494 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0494 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0494Mark01]; decide +kernel

theorem checkedPart2Row0494Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0494 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0494 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0494Mark02]; decide +kernel

theorem checkedPart2Row0494Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0494 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0494 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0494Mark03]; decide +kernel

theorem checkedPart2Row0494Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0494 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0494 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0494Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0494 : indexedFinalGate seedPart2Row0494 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0494) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0494Mark00, checkedPart2Row0494Mark01, checkedPart2Row0494Mark02, checkedPart2Row0494Mark03, checkedPart2Row0494Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0494

theorem checkedPart2Row0495Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0495 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0495 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0495Mark00]; decide +kernel

theorem checkedPart2Row0495Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0495 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0495 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0495Mark01]; decide +kernel

theorem checkedPart2Row0495Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0495 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0495 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0495Mark02]; decide +kernel

theorem checkedPart2Row0495Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0495 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0495 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0495Mark03]; decide +kernel

theorem checkedPart2Row0495Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0495 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0495 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0495Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0495 : indexedFinalGate seedPart2Row0495 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0495) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0495Mark00, checkedPart2Row0495Mark01, checkedPart2Row0495Mark02, checkedPart2Row0495Mark03, checkedPart2Row0495Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0495

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
