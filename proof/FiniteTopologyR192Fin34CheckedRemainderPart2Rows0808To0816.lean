module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0808To0816
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0808Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0808 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0808 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0808Mark00]; decide +kernel

theorem checkedPart2Row0808Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0808 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0808 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0808Mark01]; decide +kernel

theorem checkedPart2Row0808Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0808 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0808 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0808Mark02]; decide +kernel

theorem checkedPart2Row0808Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0808 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0808 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0808Mark03]; decide +kernel

theorem checkedPart2Row0808Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0808 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0808 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0808Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0808 : indexedFinalGate seedPart2Row0808 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0808) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0808Mark00, checkedPart2Row0808Mark01, checkedPart2Row0808Mark02, checkedPart2Row0808Mark03, checkedPart2Row0808Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0808

theorem checkedPart2Row0809Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0809 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0809 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0809Mark00]; decide +kernel

theorem checkedPart2Row0809Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0809 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0809 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0809Mark01]; decide +kernel

theorem checkedPart2Row0809Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0809 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0809 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0809Mark02]; decide +kernel

theorem checkedPart2Row0809Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0809 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0809 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0809Mark03]; decide +kernel

theorem checkedPart2Row0809Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0809 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0809 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0809Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0809 : indexedFinalGate seedPart2Row0809 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0809) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0809Mark00, checkedPart2Row0809Mark01, checkedPart2Row0809Mark02, checkedPart2Row0809Mark03, checkedPart2Row0809Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0809

theorem checkedPart2Row0810Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0810 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0810 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0810Mark00]; decide +kernel

theorem checkedPart2Row0810Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0810 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0810 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0810Mark01]; decide +kernel

theorem checkedPart2Row0810Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0810 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0810 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0810Mark02]; decide +kernel

theorem checkedPart2Row0810Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0810 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0810 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0810Mark03]; decide +kernel

theorem checkedPart2Row0810Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0810 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0810 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0810Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0810 : indexedFinalGate seedPart2Row0810 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0810) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0810Mark00, checkedPart2Row0810Mark01, checkedPart2Row0810Mark02, checkedPart2Row0810Mark03, checkedPart2Row0810Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0810

theorem checkedPart2Row0811Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0811 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0811 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0811Mark00]; decide +kernel

theorem checkedPart2Row0811Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0811 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0811 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0811Mark01]; decide +kernel

theorem checkedPart2Row0811Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0811 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0811 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0811Mark02]; decide +kernel

theorem checkedPart2Row0811Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0811 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0811 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0811Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0811 : indexedFinalGate seedPart2Row0811 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0811) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0811Mark00, checkedPart2Row0811Mark01, checkedPart2Row0811Mark02, checkedPart2Row0811Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0811

theorem checkedPart2Row0812Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0812 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0812 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0812Mark00]; decide +kernel

theorem checkedPart2Row0812Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0812 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0812 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0812Mark01]; decide +kernel

theorem checkedPart2Row0812Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0812 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0812 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0812Mark02]; decide +kernel

theorem checkedPart2Row0812Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0812 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0812 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0812Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0812 : indexedFinalGate seedPart2Row0812 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0812) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0812Mark00, checkedPart2Row0812Mark01, checkedPart2Row0812Mark02, checkedPart2Row0812Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0812

theorem checkedPart2Row0813Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0813 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0813 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0813Mark00]; decide +kernel

theorem checkedPart2Row0813Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0813 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0813 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0813Mark01]; decide +kernel

theorem checkedPart2Row0813Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0813 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0813 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0813Mark02]; decide +kernel

theorem checkedPart2Row0813Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0813 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0813 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0813Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0813 : indexedFinalGate seedPart2Row0813 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0813) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0813Mark00, checkedPart2Row0813Mark01, checkedPart2Row0813Mark02, checkedPart2Row0813Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0813

theorem checkedPart2Row0814Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0814 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0814 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0814Mark00]; decide +kernel

theorem checkedPart2Row0814Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0814 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0814 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0814Mark01]; decide +kernel

theorem checkedPart2Row0814Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0814 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0814 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0814Mark02]; decide +kernel

theorem checkedPart2Row0814Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0814 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0814 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0814Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0814 : indexedFinalGate seedPart2Row0814 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0814) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0814Mark00, checkedPart2Row0814Mark01, checkedPart2Row0814Mark02, checkedPart2Row0814Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0814

theorem checkedPart2Row0815Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0815 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0815 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0815Mark00]; decide +kernel

theorem checkedPart2Row0815Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0815 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0815 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0815Mark01]; decide +kernel

theorem checkedPart2Row0815Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0815 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0815 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0815Mark02]; decide +kernel

theorem checkedPart2Row0815Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0815 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0815 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0815Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0815 : indexedFinalGate seedPart2Row0815 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0815) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0815Mark00, checkedPart2Row0815Mark01, checkedPart2Row0815Mark02, checkedPart2Row0815Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0815

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
