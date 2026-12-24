module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0824To0832
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0824Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0824 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0824 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0824Mark00]; decide +kernel

theorem checkedPart2Row0824Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0824 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0824 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0824Mark01]; decide +kernel

theorem checkedPart2Row0824Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0824 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0824 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0824Mark02]; decide +kernel

theorem checkedPart2Row0824Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0824 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0824 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0824Mark03]; decide +kernel

theorem checkedPart2Row0824Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0824 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0824 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0824Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0824 : indexedFinalGate seedPart2Row0824 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0824) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0824Mark00, checkedPart2Row0824Mark01, checkedPart2Row0824Mark02, checkedPart2Row0824Mark03, checkedPart2Row0824Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0824

theorem checkedPart2Row0825Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0825 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0825 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0825Mark00]; decide +kernel

theorem checkedPart2Row0825Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0825 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0825 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0825Mark01]; decide +kernel

theorem checkedPart2Row0825Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0825 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0825 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0825Mark02]; decide +kernel

theorem checkedPart2Row0825Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0825 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0825 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0825Mark03]; decide +kernel

theorem checkedPart2Row0825Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0825 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0825 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0825Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0825 : indexedFinalGate seedPart2Row0825 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0825) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0825Mark00, checkedPart2Row0825Mark01, checkedPart2Row0825Mark02, checkedPart2Row0825Mark03, checkedPart2Row0825Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0825

theorem checkedPart2Row0826Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0826 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0826 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0826Mark00]; decide +kernel

theorem checkedPart2Row0826Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0826 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0826 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0826Mark01]; decide +kernel

theorem checkedPart2Row0826Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0826 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0826 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0826Mark02]; decide +kernel

theorem checkedPart2Row0826Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0826 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0826 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0826Mark03]; decide +kernel

theorem checkedPart2Row0826Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0826 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0826 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0826Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0826 : indexedFinalGate seedPart2Row0826 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0826) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0826Mark00, checkedPart2Row0826Mark01, checkedPart2Row0826Mark02, checkedPart2Row0826Mark03, checkedPart2Row0826Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0826

theorem checkedPart2Row0827Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0827 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0827 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0827Mark00]; decide +kernel

theorem checkedPart2Row0827Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0827 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0827 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0827Mark01]; decide +kernel

theorem checkedPart2Row0827Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0827 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0827 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0827Mark02]; decide +kernel

theorem checkedPart2Row0827Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0827 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0827 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0827Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0827 : indexedFinalGate seedPart2Row0827 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0827) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0827Mark00, checkedPart2Row0827Mark01, checkedPart2Row0827Mark02, checkedPart2Row0827Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0827

theorem checkedPart2Row0828Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0828 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0828 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0828Mark00]; decide +kernel

theorem checkedPart2Row0828Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0828 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0828 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0828Mark01]; decide +kernel

theorem checkedPart2Row0828Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0828 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0828 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0828Mark02]; decide +kernel

theorem checkedPart2Row0828Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0828 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0828 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0828Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0828 : indexedFinalGate seedPart2Row0828 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0828) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0828Mark00, checkedPart2Row0828Mark01, checkedPart2Row0828Mark02, checkedPart2Row0828Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0828

theorem checkedPart2Row0829Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0829 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0829 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0829Mark00]; decide +kernel

theorem checkedPart2Row0829Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0829 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0829 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0829Mark01]; decide +kernel

theorem checkedPart2Row0829Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0829 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0829 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0829Mark02]; decide +kernel

theorem checkedPart2Row0829Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0829 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0829 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0829Mark03]; decide +kernel

theorem checkedPart2Row0829Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0829 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0829 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0829Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0829 : indexedFinalGate seedPart2Row0829 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0829) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0829Mark00, checkedPart2Row0829Mark01, checkedPart2Row0829Mark02, checkedPart2Row0829Mark03, checkedPart2Row0829Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0829

theorem checkedPart2Row0830Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0830 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0830 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0830Mark00]; decide +kernel

theorem checkedPart2Row0830Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0830 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0830 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0830Mark01]; decide +kernel

theorem checkedPart2Row0830Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0830 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0830 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0830Mark02]; decide +kernel

theorem checkedPart2Row0830Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0830 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0830 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0830Mark03]; decide +kernel

theorem checkedPart2Row0830Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0830 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0830 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0830Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0830 : indexedFinalGate seedPart2Row0830 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0830) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0830Mark00, checkedPart2Row0830Mark01, checkedPart2Row0830Mark02, checkedPart2Row0830Mark03, checkedPart2Row0830Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0830

theorem checkedPart2Row0831Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0831 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0831 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0831Mark00]; decide +kernel

theorem checkedPart2Row0831Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0831 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0831 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0831Mark01]; decide +kernel

theorem checkedPart2Row0831Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0831 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0831 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0831Mark02]; decide +kernel

theorem checkedPart2Row0831Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0831 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0831 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0831Mark03]; decide +kernel

theorem checkedPart2Row0831Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0831 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0831 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0831Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0831 : indexedFinalGate seedPart2Row0831 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0831) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0831Mark00, checkedPart2Row0831Mark01, checkedPart2Row0831Mark02, checkedPart2Row0831Mark03, checkedPart2Row0831Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0831

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
