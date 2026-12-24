module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0688To0696
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0688Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0688 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0688 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0688Mark00]; decide +kernel

theorem checkedPart2Row0688Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0688 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0688 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0688Mark01]; decide +kernel

theorem checkedPart2Row0688Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0688 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0688 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0688Mark02]; decide +kernel

theorem checkedPart2Row0688Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0688 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0688 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0688Mark03]; decide +kernel

theorem checkedPart2Row0688Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0688 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0688 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0688Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0688 : indexedFinalGate seedPart2Row0688 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0688) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0688Mark00, checkedPart2Row0688Mark01, checkedPart2Row0688Mark02, checkedPart2Row0688Mark03, checkedPart2Row0688Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0688

theorem checkedPart2Row0689Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0689 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0689 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0689Mark00]; decide +kernel

theorem checkedPart2Row0689Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0689 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0689 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0689Mark01]; decide +kernel

theorem checkedPart2Row0689Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0689 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0689 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0689Mark02]; decide +kernel

theorem checkedPart2Row0689Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0689 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0689 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0689Mark03]; decide +kernel

theorem checkedPart2Row0689Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0689 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0689 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0689Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0689 : indexedFinalGate seedPart2Row0689 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0689) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0689Mark00, checkedPart2Row0689Mark01, checkedPart2Row0689Mark02, checkedPart2Row0689Mark03, checkedPart2Row0689Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0689

theorem checkedPart2Row0690Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0690 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0690 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0690Mark00]; decide +kernel

theorem checkedPart2Row0690Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0690 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0690 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0690Mark01]; decide +kernel

theorem checkedPart2Row0690Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0690 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0690 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0690Mark02]; decide +kernel

theorem checkedPart2Row0690Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0690 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0690 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0690Mark03]; decide +kernel

theorem checkedPart2Row0690Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0690 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0690 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0690Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0690 : indexedFinalGate seedPart2Row0690 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0690) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0690Mark00, checkedPart2Row0690Mark01, checkedPart2Row0690Mark02, checkedPart2Row0690Mark03, checkedPart2Row0690Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0690

theorem checkedPart2Row0691Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0691 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0691 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0691Mark00]; decide +kernel

theorem checkedPart2Row0691Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0691 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0691 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0691Mark01]; decide +kernel

theorem checkedPart2Row0691Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0691 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0691 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0691Mark02]; decide +kernel

theorem checkedPart2Row0691Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0691 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0691 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0691Mark03]; decide +kernel

theorem checkedPart2Row0691Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0691 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0691 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0691Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0691 : indexedFinalGate seedPart2Row0691 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0691) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0691Mark00, checkedPart2Row0691Mark01, checkedPart2Row0691Mark02, checkedPart2Row0691Mark03, checkedPart2Row0691Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0691

theorem checkedPart2Row0692Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0692 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0692 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0692Mark00]; decide +kernel

theorem checkedPart2Row0692Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0692 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0692 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0692Mark01]; decide +kernel

theorem checkedPart2Row0692Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0692 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0692 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0692Mark02]; decide +kernel

theorem checkedPart2Row0692Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0692 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0692 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0692Mark03]; decide +kernel

theorem checkedPart2Row0692Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0692 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0692 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0692Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0692 : indexedFinalGate seedPart2Row0692 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0692) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0692Mark00, checkedPart2Row0692Mark01, checkedPart2Row0692Mark02, checkedPart2Row0692Mark03, checkedPart2Row0692Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0692

theorem checkedPart2Row0693Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0693 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0693 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0693Mark00]; decide +kernel

theorem checkedPart2Row0693Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0693 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0693 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0693Mark01]; decide +kernel

theorem checkedPart2Row0693Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0693 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0693 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0693Mark02]; decide +kernel

theorem checkedPart2Row0693Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0693 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0693 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0693Mark03]; decide +kernel

theorem checkedPart2Row0693Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0693 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0693 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0693Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0693 : indexedFinalGate seedPart2Row0693 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0693) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0693Mark00, checkedPart2Row0693Mark01, checkedPart2Row0693Mark02, checkedPart2Row0693Mark03, checkedPart2Row0693Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0693

theorem checkedPart2Row0694Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0694 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0694 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0694Mark00]; decide +kernel

theorem checkedPart2Row0694Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0694 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0694 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0694Mark01]; decide +kernel

theorem checkedPart2Row0694Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0694 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0694 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0694Mark02]; decide +kernel

theorem checkedPart2Row0694Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0694 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0694 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0694Mark03]; decide +kernel

theorem checkedPart2Row0694Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0694 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0694 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0694Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0694 : indexedFinalGate seedPart2Row0694 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0694) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0694Mark00, checkedPart2Row0694Mark01, checkedPart2Row0694Mark02, checkedPart2Row0694Mark03, checkedPart2Row0694Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0694

theorem checkedPart2Row0695Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0695 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0695 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0695Mark00]; decide +kernel

theorem checkedPart2Row0695Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0695 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0695 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0695Mark01]; decide +kernel

theorem checkedPart2Row0695Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0695 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0695 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0695Mark02]; decide +kernel

theorem checkedPart2Row0695Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0695 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0695 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0695Mark03]; decide +kernel

theorem checkedPart2Row0695Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0695 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0695 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0695Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0695 : indexedFinalGate seedPart2Row0695 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0695) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0695Mark00, checkedPart2Row0695Mark01, checkedPart2Row0695Mark02, checkedPart2Row0695Mark03, checkedPart2Row0695Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0695

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
