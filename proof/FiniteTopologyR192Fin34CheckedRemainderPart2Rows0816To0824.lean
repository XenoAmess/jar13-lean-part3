module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0816To0824
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0816Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0816 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0816 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0816Mark00]; decide +kernel

theorem checkedPart2Row0816Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0816 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0816 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0816Mark01]; decide +kernel

theorem checkedPart2Row0816Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0816 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0816 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0816Mark02]; decide +kernel

theorem checkedPart2Row0816Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0816 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0816 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0816Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0816 : indexedFinalGate seedPart2Row0816 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0816) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0816Mark00, checkedPart2Row0816Mark01, checkedPart2Row0816Mark02, checkedPart2Row0816Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0816

theorem checkedPart2Row0817Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0817 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0817 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0817Mark00]; decide +kernel

theorem checkedPart2Row0817Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0817 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0817 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0817Mark01]; decide +kernel

theorem checkedPart2Row0817Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0817 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0817 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0817Mark02]; decide +kernel

theorem checkedPart2Row0817Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0817 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0817 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0817Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0817 : indexedFinalGate seedPart2Row0817 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0817) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0817Mark00, checkedPart2Row0817Mark01, checkedPart2Row0817Mark02, checkedPart2Row0817Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0817

theorem checkedPart2Row0818Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0818 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0818 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0818Mark00]; decide +kernel

theorem checkedPart2Row0818Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0818 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0818 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0818Mark01]; decide +kernel

theorem checkedPart2Row0818Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0818 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0818 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0818Mark02]; decide +kernel

theorem checkedPart2Row0818Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0818 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0818 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0818Mark03]; decide +kernel

theorem checkedPart2Row0818Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0818 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0818 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0818Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0818 : indexedFinalGate seedPart2Row0818 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0818) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0818Mark00, checkedPart2Row0818Mark01, checkedPart2Row0818Mark02, checkedPart2Row0818Mark03, checkedPart2Row0818Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0818

theorem checkedPart2Row0819Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0819 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0819 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0819Mark00]; decide +kernel

theorem checkedPart2Row0819Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0819 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0819 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0819Mark01]; decide +kernel

theorem checkedPart2Row0819Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0819 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0819 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0819Mark02]; decide +kernel

theorem checkedPart2Row0819Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0819 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0819 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0819Mark03]; decide +kernel

theorem checkedPart2Row0819Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0819 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0819 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0819Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0819 : indexedFinalGate seedPart2Row0819 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0819) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0819Mark00, checkedPart2Row0819Mark01, checkedPart2Row0819Mark02, checkedPart2Row0819Mark03, checkedPart2Row0819Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0819

theorem checkedPart2Row0820Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0820 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0820 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0820Mark00]; decide +kernel

theorem checkedPart2Row0820Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0820 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0820 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0820Mark01]; decide +kernel

theorem checkedPart2Row0820Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0820 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0820 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0820Mark02]; decide +kernel

theorem checkedPart2Row0820Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0820 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0820 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0820Mark03]; decide +kernel

theorem checkedPart2Row0820Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0820 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0820 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0820Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0820 : indexedFinalGate seedPart2Row0820 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0820) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0820Mark00, checkedPart2Row0820Mark01, checkedPart2Row0820Mark02, checkedPart2Row0820Mark03, checkedPart2Row0820Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0820

theorem checkedPart2Row0821Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0821 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0821 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0821Mark00]; decide +kernel

theorem checkedPart2Row0821Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0821 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0821 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0821Mark01]; decide +kernel

theorem checkedPart2Row0821Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0821 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0821 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0821Mark02]; decide +kernel

theorem checkedPart2Row0821Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0821 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0821 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0821Mark03]; decide +kernel

theorem checkedPart2Row0821Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0821 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0821 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0821Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0821 : indexedFinalGate seedPart2Row0821 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0821) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0821Mark00, checkedPart2Row0821Mark01, checkedPart2Row0821Mark02, checkedPart2Row0821Mark03, checkedPart2Row0821Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0821

theorem checkedPart2Row0822Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0822 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0822 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0822Mark00]; decide +kernel

theorem checkedPart2Row0822Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0822 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0822 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0822Mark01]; decide +kernel

theorem checkedPart2Row0822Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0822 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0822 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0822Mark02]; decide +kernel

theorem checkedPart2Row0822Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0822 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0822 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0822Mark03]; decide +kernel

theorem checkedPart2Row0822Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0822 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0822 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0822Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0822 : indexedFinalGate seedPart2Row0822 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0822) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0822Mark00, checkedPart2Row0822Mark01, checkedPart2Row0822Mark02, checkedPart2Row0822Mark03, checkedPart2Row0822Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0822

theorem checkedPart2Row0823Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0823 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0823 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0823Mark00]; decide +kernel

theorem checkedPart2Row0823Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0823 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0823 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0823Mark01]; decide +kernel

theorem checkedPart2Row0823Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0823 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0823 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0823Mark02]; decide +kernel

theorem checkedPart2Row0823Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0823 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0823 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0823Mark03]; decide +kernel

theorem checkedPart2Row0823Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0823 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0823 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0823Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0823 : indexedFinalGate seedPart2Row0823 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0823) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0823Mark00, checkedPart2Row0823Mark01, checkedPart2Row0823Mark02, checkedPart2Row0823Mark03, checkedPart2Row0823Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0823

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
