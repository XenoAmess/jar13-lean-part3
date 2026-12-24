module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0680To0688
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0680Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0680 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0680 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0680Mark00]; decide +kernel

theorem checkedPart2Row0680Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0680 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0680 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0680Mark01]; decide +kernel

theorem checkedPart2Row0680Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0680 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0680 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0680Mark02]; decide +kernel

theorem checkedPart2Row0680Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0680 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0680 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0680Mark03]; decide +kernel

theorem checkedPart2Row0680Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0680 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0680 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0680Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0680 : indexedFinalGate seedPart2Row0680 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0680) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0680Mark00, checkedPart2Row0680Mark01, checkedPart2Row0680Mark02, checkedPart2Row0680Mark03, checkedPart2Row0680Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0680

theorem checkedPart2Row0681Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0681 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0681 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0681Mark00]; decide +kernel

theorem checkedPart2Row0681Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0681 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0681 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0681Mark01]; decide +kernel

theorem checkedPart2Row0681Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0681 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0681 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0681Mark02]; decide +kernel

theorem checkedPart2Row0681Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0681 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0681 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0681Mark03]; decide +kernel

theorem checkedPart2Row0681Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0681 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0681 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0681Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0681 : indexedFinalGate seedPart2Row0681 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0681) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0681Mark00, checkedPart2Row0681Mark01, checkedPart2Row0681Mark02, checkedPart2Row0681Mark03, checkedPart2Row0681Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0681

theorem checkedPart2Row0682Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0682 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0682 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0682Mark00]; decide +kernel

theorem checkedPart2Row0682Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0682 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0682 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0682Mark01]; decide +kernel

theorem checkedPart2Row0682Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0682 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0682 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0682Mark02]; decide +kernel

theorem checkedPart2Row0682Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0682 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0682 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0682Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0682 : indexedFinalGate seedPart2Row0682 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0682) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0682Mark00, checkedPart2Row0682Mark01, checkedPart2Row0682Mark02, checkedPart2Row0682Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0682

theorem checkedPart2Row0683Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0683 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0683 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0683Mark00]; decide +kernel

theorem checkedPart2Row0683Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0683 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0683 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0683Mark01]; decide +kernel

theorem checkedPart2Row0683Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0683 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0683 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0683Mark02]; decide +kernel

theorem checkedPart2Row0683Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0683 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0683 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0683Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0683 : indexedFinalGate seedPart2Row0683 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0683) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0683Mark00, checkedPart2Row0683Mark01, checkedPart2Row0683Mark02, checkedPart2Row0683Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0683

theorem checkedPart2Row0684Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0684 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0684 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0684Mark00]; decide +kernel

theorem checkedPart2Row0684Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0684 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0684 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0684Mark01]; decide +kernel

theorem checkedPart2Row0684Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0684 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0684 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0684Mark02]; decide +kernel

theorem checkedPart2Row0684Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0684 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0684 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0684Mark03]; decide +kernel

theorem checkedPart2Row0684Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0684 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0684 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0684Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0684 : indexedFinalGate seedPart2Row0684 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0684) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0684Mark00, checkedPart2Row0684Mark01, checkedPart2Row0684Mark02, checkedPart2Row0684Mark03, checkedPart2Row0684Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0684

theorem checkedPart2Row0685Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0685 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0685 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0685Mark00]; decide +kernel

theorem checkedPart2Row0685Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0685 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0685 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0685Mark01]; decide +kernel

theorem checkedPart2Row0685Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0685 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0685 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0685Mark02]; decide +kernel

theorem checkedPart2Row0685Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0685 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0685 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0685Mark03]; decide +kernel

theorem checkedPart2Row0685Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0685 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0685 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0685Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0685 : indexedFinalGate seedPart2Row0685 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0685) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0685Mark00, checkedPart2Row0685Mark01, checkedPart2Row0685Mark02, checkedPart2Row0685Mark03, checkedPart2Row0685Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0685

theorem checkedPart2Row0686Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0686 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0686 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0686Mark00]; decide +kernel

theorem checkedPart2Row0686Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0686 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0686 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0686Mark01]; decide +kernel

theorem checkedPart2Row0686Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0686 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0686 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0686Mark02]; decide +kernel

theorem checkedPart2Row0686Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0686 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0686 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0686Mark03]; decide +kernel

theorem checkedPart2Row0686Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0686 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0686 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0686Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0686 : indexedFinalGate seedPart2Row0686 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0686) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0686Mark00, checkedPart2Row0686Mark01, checkedPart2Row0686Mark02, checkedPart2Row0686Mark03, checkedPart2Row0686Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0686

theorem checkedPart2Row0687Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0687 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0687 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0687Mark00]; decide +kernel

theorem checkedPart2Row0687Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0687 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0687 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0687Mark01]; decide +kernel

theorem checkedPart2Row0687Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0687 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0687 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0687Mark02]; decide +kernel

theorem checkedPart2Row0687Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0687 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0687 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0687Mark03]; decide +kernel

theorem checkedPart2Row0687Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0687 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0687 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0687Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0687 : indexedFinalGate seedPart2Row0687 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0687) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0687Mark00, checkedPart2Row0687Mark01, checkedPart2Row0687Mark02, checkedPart2Row0687Mark03, checkedPart2Row0687Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0687

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
