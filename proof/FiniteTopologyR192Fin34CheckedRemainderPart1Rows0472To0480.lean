module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0472To0480
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0472Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0472 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0472 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0472Mark00]; decide +kernel

theorem checkedPart1Row0472Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0472 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0472 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0472Mark01]; decide +kernel

theorem checkedPart1Row0472Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0472 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0472 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0472Mark02]; decide +kernel

theorem checkedPart1Row0472Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0472 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0472 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0472Mark03]; decide +kernel

theorem checkedPart1Row0472Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0472 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0472 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0472Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0472 : indexedFinalGate seedPart1Row0472 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0472) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0472Mark00, checkedPart1Row0472Mark01, checkedPart1Row0472Mark02, checkedPart1Row0472Mark03, checkedPart1Row0472Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0472

theorem checkedPart1Row0473Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0473 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0473 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0473Mark00]; decide +kernel

theorem checkedPart1Row0473Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0473 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0473 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0473Mark01]; decide +kernel

theorem checkedPart1Row0473Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0473 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0473 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0473Mark02]; decide +kernel

theorem checkedPart1Row0473Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0473 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0473 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0473Mark03]; decide +kernel

theorem checkedPart1Row0473Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0473 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0473 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0473Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0473 : indexedFinalGate seedPart1Row0473 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0473) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0473Mark00, checkedPart1Row0473Mark01, checkedPart1Row0473Mark02, checkedPart1Row0473Mark03, checkedPart1Row0473Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0473

theorem checkedPart1Row0474Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0474 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0474 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0474Mark00]; decide +kernel

theorem checkedPart1Row0474Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0474 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0474 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0474Mark01]; decide +kernel

theorem checkedPart1Row0474Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0474 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0474 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0474Mark02]; decide +kernel

theorem checkedPart1Row0474Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0474 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0474 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0474Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0474 : indexedFinalGate seedPart1Row0474 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0474) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0474Mark00, checkedPart1Row0474Mark01, checkedPart1Row0474Mark02, checkedPart1Row0474Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0474

theorem checkedPart1Row0475Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0475 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0475 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0475Mark00]; decide +kernel

theorem checkedPart1Row0475Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0475 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0475 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0475Mark01]; decide +kernel

theorem checkedPart1Row0475Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0475 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0475 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0475Mark02]; decide +kernel

theorem checkedPart1Row0475Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0475 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0475 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0475Mark03]; decide +kernel

theorem checkedPart1Row0475Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0475 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0475 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0475Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0475 : indexedFinalGate seedPart1Row0475 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0475) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0475Mark00, checkedPart1Row0475Mark01, checkedPart1Row0475Mark02, checkedPart1Row0475Mark03, checkedPart1Row0475Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0475

theorem checkedPart1Row0476Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0476 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0476 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0476Mark00]; decide +kernel

theorem checkedPart1Row0476Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0476 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0476 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0476Mark01]; decide +kernel

theorem checkedPart1Row0476Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0476 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0476 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0476Mark02]; decide +kernel

theorem checkedPart1Row0476Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0476 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0476 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0476Mark03]; decide +kernel

theorem checkedPart1Row0476Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0476 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0476 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0476Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0476 : indexedFinalGate seedPart1Row0476 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0476) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0476Mark00, checkedPart1Row0476Mark01, checkedPart1Row0476Mark02, checkedPart1Row0476Mark03, checkedPart1Row0476Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0476

theorem checkedPart1Row0477Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0477 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0477 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0477Mark00]; decide +kernel

theorem checkedPart1Row0477Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0477 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0477 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0477Mark01]; decide +kernel

theorem checkedPart1Row0477Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0477 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0477 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0477Mark02]; decide +kernel

theorem checkedPart1Row0477Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0477 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0477 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0477Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0477 : indexedFinalGate seedPart1Row0477 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0477) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0477Mark00, checkedPart1Row0477Mark01, checkedPart1Row0477Mark02, checkedPart1Row0477Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0477

theorem checkedPart1Row0478Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0478 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0478 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0478Mark00]; decide +kernel

theorem checkedPart1Row0478Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0478 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0478 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0478Mark01]; decide +kernel

theorem checkedPart1Row0478Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0478 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0478 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0478Mark02]; decide +kernel

theorem checkedPart1Row0478Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0478 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0478 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0478Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0478 : indexedFinalGate seedPart1Row0478 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0478) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0478Mark00, checkedPart1Row0478Mark01, checkedPart1Row0478Mark02, checkedPart1Row0478Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0478

theorem checkedPart1Row0479Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0479 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0479 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0479Mark00]; decide +kernel

theorem checkedPart1Row0479Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0479 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0479 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0479Mark01]; decide +kernel

theorem checkedPart1Row0479Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0479 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0479 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0479Mark02]; decide +kernel

theorem checkedPart1Row0479Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0479 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0479 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0479Mark03]; decide +kernel

theorem checkedPart1Row0479Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0479 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0479 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0479Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0479 : indexedFinalGate seedPart1Row0479 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0479) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0479Mark00, checkedPart1Row0479Mark01, checkedPart1Row0479Mark02, checkedPart1Row0479Mark03, checkedPart1Row0479Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0479

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
