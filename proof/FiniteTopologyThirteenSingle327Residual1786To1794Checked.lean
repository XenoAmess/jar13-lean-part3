module

public import FiniteTopologyThirteenSingle327Residual1786To1794Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1786Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1786 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1786 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1786Mark00]
  decide +kernel

theorem checkedPart2Row1786Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1786 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1786 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1786Mark01]
  decide +kernel

theorem checkedPart2Row1786Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1786 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1786 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1786Mark02]
  decide +kernel

theorem checkedPart2Row1786Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1786 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1786 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1786Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1786 : indexedFinalGate seedPart2Row1786 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1786) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1786Mark00, checkedPart2Row1786Mark01, checkedPart2Row1786Mark02, checkedPart2Row1786Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1786

theorem checkedPart2Row1787Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1787 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1787 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1787Mark00]
  decide +kernel

theorem checkedPart2Row1787Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1787 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1787 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1787Mark01]
  decide +kernel

theorem checkedPart2Row1787Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1787 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1787 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1787Mark02]
  decide +kernel

theorem checkedPart2Row1787Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1787 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1787 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1787Mark03]
  decide +kernel

theorem checkedPart2Row1787Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1787 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1787 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1787Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1787 : indexedFinalGate seedPart2Row1787 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1787) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1787Mark00, checkedPart2Row1787Mark01, checkedPart2Row1787Mark02, checkedPart2Row1787Mark03, checkedPart2Row1787Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1787

theorem checkedPart2Row1788Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1788 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1788 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1788Mark00]
  decide +kernel

theorem checkedPart2Row1788Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1788 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1788 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1788Mark01]
  decide +kernel

theorem checkedPart2Row1788Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1788 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1788 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1788Mark02]
  decide +kernel

theorem checkedPart2Row1788Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1788 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1788 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1788Mark03]
  decide +kernel

theorem checkedPart2Row1788Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1788 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1788 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1788Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1788 : indexedFinalGate seedPart2Row1788 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1788) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1788Mark00, checkedPart2Row1788Mark01, checkedPart2Row1788Mark02, checkedPart2Row1788Mark03, checkedPart2Row1788Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1788

theorem checkedPart2Row1789Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1789 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1789 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1789Mark00]
  decide +kernel

theorem checkedPart2Row1789Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1789 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1789 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1789Mark01]
  decide +kernel

theorem checkedPart2Row1789Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1789 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1789 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1789Mark02]
  decide +kernel

theorem checkedPart2Row1789Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1789 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1789 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1789Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1789 : indexedFinalGate seedPart2Row1789 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1789) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1789Mark00, checkedPart2Row1789Mark01, checkedPart2Row1789Mark02, checkedPart2Row1789Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1789

theorem checkedPart2Row1790Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1790 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1790 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1790Mark00]
  decide +kernel

theorem checkedPart2Row1790Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1790 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1790 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1790Mark01]
  decide +kernel

theorem checkedPart2Row1790Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1790 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1790 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1790Mark02]
  decide +kernel

theorem checkedPart2Row1790Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1790 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1790 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1790Mark03]
  decide +kernel

theorem checkedPart2Row1790Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1790 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1790 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1790Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1790 : indexedFinalGate seedPart2Row1790 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1790) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1790Mark00, checkedPart2Row1790Mark01, checkedPart2Row1790Mark02, checkedPart2Row1790Mark03, checkedPart2Row1790Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1790

theorem checkedPart2Row1791Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1791 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1791 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1791Mark00]
  decide +kernel

theorem checkedPart2Row1791Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1791 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1791 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1791Mark01]
  decide +kernel

theorem checkedPart2Row1791Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1791 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1791 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1791Mark02]
  decide +kernel

theorem checkedPart2Row1791Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1791 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1791 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1791Mark03]
  decide +kernel

theorem checkedPart2Row1791Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1791 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1791 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1791Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1791 : indexedFinalGate seedPart2Row1791 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1791) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1791Mark00, checkedPart2Row1791Mark01, checkedPart2Row1791Mark02, checkedPart2Row1791Mark03, checkedPart2Row1791Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1791

theorem checkedPart2Row1792Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1792 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1792 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1792Mark00]
  decide +kernel

theorem checkedPart2Row1792Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1792 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1792 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1792Mark01]
  decide +kernel

theorem checkedPart2Row1792Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1792 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1792 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1792Mark02]
  decide +kernel

theorem checkedPart2Row1792Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1792 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1792 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1792Mark03]
  decide +kernel

theorem checkedPart2Row1792Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1792 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1792 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1792Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1792 : indexedFinalGate seedPart2Row1792 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1792) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1792Mark00, checkedPart2Row1792Mark01, checkedPart2Row1792Mark02, checkedPart2Row1792Mark03, checkedPart2Row1792Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1792

theorem checkedPart2Row1793Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1793 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1793 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1793Mark00]
  decide +kernel

theorem checkedPart2Row1793Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1793 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1793 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1793Mark01]
  decide +kernel

theorem checkedPart2Row1793Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1793 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1793 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1793Mark02]
  decide +kernel

theorem checkedPart2Row1793Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1793 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1793 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1793Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1793 : indexedFinalGate seedPart2Row1793 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1793) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1793Mark00, checkedPart2Row1793Mark01, checkedPart2Row1793Mark02, checkedPart2Row1793Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1793

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
