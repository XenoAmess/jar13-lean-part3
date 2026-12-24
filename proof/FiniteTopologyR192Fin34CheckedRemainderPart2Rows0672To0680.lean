module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0672To0680
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0672Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0672 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0672 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0672Mark00]; decide +kernel

theorem checkedPart2Row0672Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0672 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0672 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0672Mark01]; decide +kernel

theorem checkedPart2Row0672Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0672 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0672 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0672Mark02]; decide +kernel

theorem checkedPart2Row0672Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0672 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0672 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0672Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0672 : indexedFinalGate seedPart2Row0672 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0672) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0672Mark00, checkedPart2Row0672Mark01, checkedPart2Row0672Mark02, checkedPart2Row0672Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0672

theorem checkedPart2Row0673Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0673 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0673 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0673Mark00]; decide +kernel

theorem checkedPart2Row0673Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0673 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0673 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0673Mark01]; decide +kernel

theorem checkedPart2Row0673Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0673 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0673 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0673Mark02]; decide +kernel

theorem checkedPart2Row0673Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0673 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0673 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0673Mark03]; decide +kernel

theorem checkedPart2Row0673Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0673 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0673 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0673Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0673 : indexedFinalGate seedPart2Row0673 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0673) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0673Mark00, checkedPart2Row0673Mark01, checkedPart2Row0673Mark02, checkedPart2Row0673Mark03, checkedPart2Row0673Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0673

theorem checkedPart2Row0674Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0674 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0674 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0674Mark00]; decide +kernel

theorem checkedPart2Row0674Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0674 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0674 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0674Mark01]; decide +kernel

theorem checkedPart2Row0674Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0674 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0674 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0674Mark02]; decide +kernel

theorem checkedPart2Row0674Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0674 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0674 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0674Mark03]; decide +kernel

theorem checkedPart2Row0674Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0674 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0674 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0674Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0674 : indexedFinalGate seedPart2Row0674 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0674) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0674Mark00, checkedPart2Row0674Mark01, checkedPart2Row0674Mark02, checkedPart2Row0674Mark03, checkedPart2Row0674Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0674

theorem checkedPart2Row0675Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0675 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0675 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0675Mark00]; decide +kernel

theorem checkedPart2Row0675Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0675 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0675 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0675Mark01]; decide +kernel

theorem checkedPart2Row0675Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0675 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0675 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0675Mark02]; decide +kernel

theorem checkedPart2Row0675Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0675 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0675 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0675Mark03]; decide +kernel

theorem checkedPart2Row0675Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0675 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0675 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0675Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0675 : indexedFinalGate seedPart2Row0675 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0675) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0675Mark00, checkedPart2Row0675Mark01, checkedPart2Row0675Mark02, checkedPart2Row0675Mark03, checkedPart2Row0675Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0675

theorem checkedPart2Row0676Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0676 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0676 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0676Mark00]; decide +kernel

theorem checkedPart2Row0676Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0676 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0676 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0676Mark01]; decide +kernel

theorem checkedPart2Row0676Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0676 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0676 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0676Mark02]; decide +kernel

theorem checkedPart2Row0676Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0676 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0676 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0676Mark03]; decide +kernel

theorem checkedPart2Row0676Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0676 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0676 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0676Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0676 : indexedFinalGate seedPart2Row0676 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0676) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0676Mark00, checkedPart2Row0676Mark01, checkedPart2Row0676Mark02, checkedPart2Row0676Mark03, checkedPart2Row0676Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0676

theorem checkedPart2Row0677Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0677 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0677 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0677Mark00]; decide +kernel

theorem checkedPart2Row0677Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0677 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0677 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0677Mark01]; decide +kernel

theorem checkedPart2Row0677Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0677 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0677 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0677Mark02]; decide +kernel

theorem checkedPart2Row0677Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0677 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0677 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0677Mark03]; decide +kernel

theorem checkedPart2Row0677Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0677 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0677 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0677Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0677 : indexedFinalGate seedPart2Row0677 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0677) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0677Mark00, checkedPart2Row0677Mark01, checkedPart2Row0677Mark02, checkedPart2Row0677Mark03, checkedPart2Row0677Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0677

theorem checkedPart2Row0678Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0678 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0678 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0678Mark00]; decide +kernel

theorem checkedPart2Row0678Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0678 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0678 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0678Mark01]; decide +kernel

theorem checkedPart2Row0678Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0678 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0678 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0678Mark02]; decide +kernel

theorem checkedPart2Row0678Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0678 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0678 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0678Mark03]; decide +kernel

theorem checkedPart2Row0678Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0678 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0678 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0678Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0678 : indexedFinalGate seedPart2Row0678 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0678) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0678Mark00, checkedPart2Row0678Mark01, checkedPart2Row0678Mark02, checkedPart2Row0678Mark03, checkedPart2Row0678Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0678

theorem checkedPart2Row0679Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0679 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0679 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0679Mark00]; decide +kernel

theorem checkedPart2Row0679Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0679 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0679 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0679Mark01]; decide +kernel

theorem checkedPart2Row0679Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0679 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0679 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0679Mark02]; decide +kernel

theorem checkedPart2Row0679Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0679 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0679 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0679Mark03]; decide +kernel

theorem checkedPart2Row0679Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0679 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0679 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0679Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0679 : indexedFinalGate seedPart2Row0679 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0679) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0679Mark00, checkedPart2Row0679Mark01, checkedPart2Row0679Mark02, checkedPart2Row0679Mark03, checkedPart2Row0679Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0679

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
