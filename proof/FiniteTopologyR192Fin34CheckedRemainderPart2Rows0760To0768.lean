module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0760To0768
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0760Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0760 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0760 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0760Mark00]; decide +kernel

theorem checkedPart2Row0760Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0760 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0760 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0760Mark01]; decide +kernel

theorem checkedPart2Row0760Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0760 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0760 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0760Mark02]; decide +kernel

theorem checkedPart2Row0760Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0760 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0760 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0760Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0760 : indexedFinalGate seedPart2Row0760 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0760) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0760Mark00, checkedPart2Row0760Mark01, checkedPart2Row0760Mark02, checkedPart2Row0760Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0760

theorem checkedPart2Row0761Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0761 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0761 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0761Mark01]; decide +kernel

theorem checkedPart2Row0761Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0761 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0761 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0761Mark02]; decide +kernel

theorem checkedPart2Row0761Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0761 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0761 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0761Mark03]; decide +kernel

theorem checkedPart2Row0761Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0761 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0761 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0761Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0761 : indexedFinalGate seedPart2Row0761 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0761) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0761Mark01, checkedPart2Row0761Mark02, checkedPart2Row0761Mark03, checkedPart2Row0761Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0761

theorem checkedPart2Row0762Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0762 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0762 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0762Mark00]; decide +kernel

theorem checkedPart2Row0762Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0762 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0762 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0762Mark01]; decide +kernel

theorem checkedPart2Row0762Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0762 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0762 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0762Mark02]; decide +kernel

theorem checkedPart2Row0762Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0762 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0762 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0762Mark03]; decide +kernel

theorem checkedPart2Row0762Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0762 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0762 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0762Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0762 : indexedFinalGate seedPart2Row0762 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0762) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0762Mark00, checkedPart2Row0762Mark01, checkedPart2Row0762Mark02, checkedPart2Row0762Mark03, checkedPart2Row0762Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0762

theorem checkedPart2Row0763Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0763 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0763 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0763Mark00]; decide +kernel

theorem checkedPart2Row0763Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0763 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0763 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0763Mark01]; decide +kernel

theorem checkedPart2Row0763Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0763 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0763 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0763Mark02]; decide +kernel

theorem checkedPart2Row0763Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0763 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0763 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0763Mark03]; decide +kernel

theorem checkedPart2Row0763Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0763 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0763 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0763Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0763 : indexedFinalGate seedPart2Row0763 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0763) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0763Mark00, checkedPart2Row0763Mark01, checkedPart2Row0763Mark02, checkedPart2Row0763Mark03, checkedPart2Row0763Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0763

theorem checkedPart2Row0764Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0764 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0764 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0764Mark00]; decide +kernel

theorem checkedPart2Row0764Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0764 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0764 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0764Mark01]; decide +kernel

theorem checkedPart2Row0764Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0764 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0764 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0764Mark02]; decide +kernel

theorem checkedPart2Row0764Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0764 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0764 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0764Mark03]; decide +kernel

theorem checkedPart2Row0764Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0764 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0764 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0764Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0764 : indexedFinalGate seedPart2Row0764 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0764) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0764Mark00, checkedPart2Row0764Mark01, checkedPart2Row0764Mark02, checkedPart2Row0764Mark03, checkedPart2Row0764Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0764

theorem checkedPart2Row0765Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0765 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0765 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0765Mark01]; decide +kernel

theorem checkedPart2Row0765Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0765 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0765 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0765Mark02]; decide +kernel

theorem checkedPart2Row0765Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0765 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0765 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0765Mark03]; decide +kernel

theorem checkedPart2Row0765Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0765 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0765 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0765Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0765 : indexedFinalGate seedPart2Row0765 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0765) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0765Mark01, checkedPart2Row0765Mark02, checkedPart2Row0765Mark03, checkedPart2Row0765Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0765

theorem checkedPart2Row0766Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0766 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0766 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0766Mark00]; decide +kernel

theorem checkedPart2Row0766Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0766 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0766 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0766Mark01]; decide +kernel

theorem checkedPart2Row0766Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0766 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0766 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0766Mark02]; decide +kernel

theorem checkedPart2Row0766Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0766 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0766 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0766Mark03]; decide +kernel

theorem checkedPart2Row0766Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0766 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0766 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0766Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0766 : indexedFinalGate seedPart2Row0766 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0766) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0766Mark00, checkedPart2Row0766Mark01, checkedPart2Row0766Mark02, checkedPart2Row0766Mark03, checkedPart2Row0766Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0766

theorem checkedPart2Row0767Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0767 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0767 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0767Mark00]; decide +kernel

theorem checkedPart2Row0767Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0767 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0767 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0767Mark01]; decide +kernel

theorem checkedPart2Row0767Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0767 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0767 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0767Mark02]; decide +kernel

theorem checkedPart2Row0767Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0767 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0767 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0767Mark03]; decide +kernel

theorem checkedPart2Row0767Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0767 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0767 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0767Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0767 : indexedFinalGate seedPart2Row0767 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0767) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0767Mark00, checkedPart2Row0767Mark01, checkedPart2Row0767Mark02, checkedPart2Row0767Mark03, checkedPart2Row0767Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0767

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
