module

public import FiniteTopologyThirteenSingle327Residual1672To1680Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1672Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1672 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1672 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1672Mark00]
  decide +kernel

theorem checkedPart2Row1672Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1672 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1672 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1672Mark01]
  decide +kernel

theorem checkedPart2Row1672Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1672 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1672 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1672Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1672 : indexedFinalGate seedPart2Row1672 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1672) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1672Mark00, checkedPart2Row1672Mark01, checkedPart2Row1672Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1672

theorem checkedPart2Row1673Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1673 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1673 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1673Mark00]
  decide +kernel

theorem checkedPart2Row1673Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1673 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1673 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1673Mark01]
  decide +kernel

theorem checkedPart2Row1673Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1673 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1673 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1673Mark02]
  decide +kernel

theorem checkedPart2Row1673Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1673 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1673 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1673Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1673 : indexedFinalGate seedPart2Row1673 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1673) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1673Mark00, checkedPart2Row1673Mark01, checkedPart2Row1673Mark02, checkedPart2Row1673Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1673

theorem checkedPart2Row1674Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1674 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1674 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1674Mark00]
  decide +kernel

theorem checkedPart2Row1674Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1674 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1674 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1674Mark01]
  decide +kernel

theorem checkedPart2Row1674Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1674 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1674 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1674Mark02]
  decide +kernel

theorem checkedPart2Row1674Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1674 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1674 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1674Mark03]
  decide +kernel

theorem checkedPart2Row1674Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1674 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1674 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1674Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1674 : indexedFinalGate seedPart2Row1674 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1674) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1674Mark00, checkedPart2Row1674Mark01, checkedPart2Row1674Mark02, checkedPart2Row1674Mark03, checkedPart2Row1674Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1674

theorem checkedPart2Row1675Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1675 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1675 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1675Mark00]
  decide +kernel

theorem checkedPart2Row1675Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1675 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1675 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1675Mark01]
  decide +kernel

theorem checkedPart2Row1675Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1675 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1675 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1675Mark02]
  decide +kernel

theorem checkedPart2Row1675Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1675 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1675 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1675Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1675 : indexedFinalGate seedPart2Row1675 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1675) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1675Mark00, checkedPart2Row1675Mark01, checkedPart2Row1675Mark02, checkedPart2Row1675Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1675

theorem checkedPart2Row1676Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1676 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1676 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1676Mark00]
  decide +kernel

theorem checkedPart2Row1676Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1676 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1676 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1676Mark01]
  decide +kernel

theorem checkedPart2Row1676Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1676 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1676 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1676Mark02]
  decide +kernel

theorem checkedPart2Row1676Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1676 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1676 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1676Mark03]
  decide +kernel

theorem checkedPart2Row1676Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1676 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1676 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1676Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1676 : indexedFinalGate seedPart2Row1676 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1676) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1676Mark00, checkedPart2Row1676Mark01, checkedPart2Row1676Mark02, checkedPart2Row1676Mark03, checkedPart2Row1676Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1676

theorem checkedPart2Row1677Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1677 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1677 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1677Mark00]
  decide +kernel

theorem checkedPart2Row1677Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1677 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1677 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1677Mark01]
  decide +kernel

theorem checkedPart2Row1677Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1677 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1677 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1677Mark02]
  decide +kernel

theorem checkedPart2Row1677Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1677 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1677 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1677Mark03]
  decide +kernel

theorem checkedPart2Row1677Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1677 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1677 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1677Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1677 : indexedFinalGate seedPart2Row1677 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1677) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1677Mark00, checkedPart2Row1677Mark01, checkedPart2Row1677Mark02, checkedPart2Row1677Mark03, checkedPart2Row1677Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1677

theorem checkedPart2Row1678Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1678 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1678 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1678Mark00]
  decide +kernel

theorem checkedPart2Row1678Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1678 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1678 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1678Mark01]
  decide +kernel

theorem checkedPart2Row1678Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1678 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1678 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1678Mark02]
  decide +kernel

theorem checkedPart2Row1678Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1678 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1678 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1678Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1678 : indexedFinalGate seedPart2Row1678 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1678) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1678Mark00, checkedPart2Row1678Mark01, checkedPart2Row1678Mark02, checkedPart2Row1678Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1678

theorem checkedPart2Row1679Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1679 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1679 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1679Mark00]
  decide +kernel

theorem checkedPart2Row1679Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1679 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1679 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1679Mark01]
  decide +kernel

theorem checkedPart2Row1679Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1679 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1679 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1679Mark02]
  decide +kernel

theorem checkedPart2Row1679Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1679 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1679 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1679Mark03]
  decide +kernel

theorem checkedPart2Row1679Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1679 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1679 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1679Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1679 : indexedFinalGate seedPart2Row1679 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1679) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1679Mark00, checkedPart2Row1679Mark01, checkedPart2Row1679Mark02, checkedPart2Row1679Mark03, checkedPart2Row1679Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1679

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
