module

public import FiniteTopologyThirteenSingle327Residual1732To1740Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1732Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1732 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1732 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1732Mark00]
  decide +kernel

theorem checkedPart2Row1732Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1732 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1732 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1732Mark01]
  decide +kernel

theorem checkedPart2Row1732Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1732 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1732 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1732Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1732 : indexedFinalGate seedPart2Row1732 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1732) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1732Mark00, checkedPart2Row1732Mark01, checkedPart2Row1732Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1732

theorem checkedPart2Row1733Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1733 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1733 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1733Mark00]
  decide +kernel

theorem checkedPart2Row1733Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1733 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1733 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1733Mark01]
  decide +kernel

theorem checkedPart2Row1733Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1733 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1733 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1733Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1733 : indexedFinalGate seedPart2Row1733 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1733) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1733Mark00, checkedPart2Row1733Mark01, checkedPart2Row1733Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1733

theorem checkedPart2Row1734Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1734 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1734 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1734Mark00]
  decide +kernel

theorem checkedPart2Row1734Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1734 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1734 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1734Mark01]
  decide +kernel

theorem checkedPart2Row1734Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1734 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1734 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1734Mark02]
  decide +kernel

theorem checkedPart2Row1734Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1734 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1734 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1734Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1734 : indexedFinalGate seedPart2Row1734 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1734) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1734Mark00, checkedPart2Row1734Mark01, checkedPart2Row1734Mark02, checkedPart2Row1734Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1734

theorem checkedPart2Row1735Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1735 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1735 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1735Mark00]
  decide +kernel

theorem checkedPart2Row1735Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1735 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1735 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1735Mark01]
  decide +kernel

theorem checkedPart2Row1735Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1735 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1735 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1735Mark02]
  decide +kernel

theorem checkedPart2Row1735Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1735 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1735 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1735Mark03]
  decide +kernel

theorem checkedPart2Row1735Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1735 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1735 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1735Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1735 : indexedFinalGate seedPart2Row1735 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1735) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1735Mark00, checkedPart2Row1735Mark01, checkedPart2Row1735Mark02, checkedPart2Row1735Mark03, checkedPart2Row1735Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1735

theorem checkedPart2Row1736Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1736 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1736 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1736Mark00]
  decide +kernel

theorem checkedPart2Row1736Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1736 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1736 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1736Mark01]
  decide +kernel

theorem checkedPart2Row1736Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1736 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1736 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1736Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1736 : indexedFinalGate seedPart2Row1736 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1736) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1736Mark00, checkedPart2Row1736Mark01, checkedPart2Row1736Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1736

theorem checkedPart2Row1737Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1737 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1737 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1737Mark00]
  decide +kernel

theorem checkedPart2Row1737Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1737 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1737 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1737Mark01]
  decide +kernel

theorem checkedPart2Row1737Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1737 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1737 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1737Mark02]
  decide +kernel

theorem checkedPart2Row1737Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1737 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1737 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1737Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1737 : indexedFinalGate seedPart2Row1737 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1737) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1737Mark00, checkedPart2Row1737Mark01, checkedPart2Row1737Mark02, checkedPart2Row1737Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1737

theorem checkedPart2Row1738Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1738 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1738 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1738Mark00]
  decide +kernel

theorem checkedPart2Row1738Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1738 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1738 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1738Mark01]
  decide +kernel

theorem checkedPart2Row1738Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1738 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1738 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1738Mark02]
  decide +kernel

theorem checkedPart2Row1738Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1738 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1738 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1738Mark03]
  decide +kernel

theorem checkedPart2Row1738Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1738 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1738 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1738Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1738 : indexedFinalGate seedPart2Row1738 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1738) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1738Mark00, checkedPart2Row1738Mark01, checkedPart2Row1738Mark02, checkedPart2Row1738Mark03, checkedPart2Row1738Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1738

theorem checkedPart2Row1739Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1739 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1739 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1739Mark00]
  decide +kernel

theorem checkedPart2Row1739Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1739 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1739 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1739Mark01]
  decide +kernel

theorem checkedPart2Row1739Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1739 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1739 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1739Mark02]
  decide +kernel

theorem checkedPart2Row1739Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1739 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1739 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1739Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1739 : indexedFinalGate seedPart2Row1739 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1739) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1739Mark00, checkedPart2Row1739Mark01, checkedPart2Row1739Mark02, checkedPart2Row1739Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1739

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
