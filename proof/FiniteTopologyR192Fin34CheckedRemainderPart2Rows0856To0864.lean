module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0856To0864
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0856Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0856 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0856 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0856Mark00]; decide +kernel

theorem checkedPart2Row0856Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0856 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0856 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0856Mark01]; decide +kernel

theorem checkedPart2Row0856Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0856 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0856 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0856Mark02]; decide +kernel

theorem checkedPart2Row0856Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0856 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0856 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0856Mark03]; decide +kernel

theorem checkedPart2Row0856Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0856 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0856 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0856Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0856 : indexedFinalGate seedPart2Row0856 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0856) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0856Mark00, checkedPart2Row0856Mark01, checkedPart2Row0856Mark02, checkedPart2Row0856Mark03, checkedPart2Row0856Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0856

theorem checkedPart2Row0857Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0857 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0857 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0857Mark00]; decide +kernel

theorem checkedPart2Row0857Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0857 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0857 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0857Mark01]; decide +kernel

theorem checkedPart2Row0857Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0857 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0857 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0857Mark02]; decide +kernel

theorem checkedPart2Row0857Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0857 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0857 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0857Mark03]; decide +kernel

theorem checkedPart2Row0857Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0857 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0857 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0857Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0857 : indexedFinalGate seedPart2Row0857 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0857) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0857Mark00, checkedPart2Row0857Mark01, checkedPart2Row0857Mark02, checkedPart2Row0857Mark03, checkedPart2Row0857Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0857

theorem checkedPart2Row0858Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0858 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0858 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0858Mark00]; decide +kernel

theorem checkedPart2Row0858Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0858 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0858 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0858Mark01]; decide +kernel

theorem checkedPart2Row0858Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0858 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0858 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0858Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0858 : indexedFinalGate seedPart2Row0858 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0858) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0858Mark00, checkedPart2Row0858Mark01, checkedPart2Row0858Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0858

theorem checkedPart2Row0859Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0859 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0859 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0859Mark00]; decide +kernel

theorem checkedPart2Row0859Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0859 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0859 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0859Mark01]; decide +kernel

theorem checkedPart2Row0859Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0859 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0859 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0859Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0859 : indexedFinalGate seedPart2Row0859 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0859) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0859Mark00, checkedPart2Row0859Mark01, checkedPart2Row0859Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0859

theorem checkedPart2Row0860Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0860 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0860 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0860Mark00]; decide +kernel

theorem checkedPart2Row0860Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0860 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0860 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0860Mark01]; decide +kernel

theorem checkedPart2Row0860Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0860 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0860 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0860Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0860 : indexedFinalGate seedPart2Row0860 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0860) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0860Mark00, checkedPart2Row0860Mark01, checkedPart2Row0860Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0860

theorem checkedPart2Row0861Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0861 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0861 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0861Mark00]; decide +kernel

theorem checkedPart2Row0861Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0861 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0861 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0861Mark01]; decide +kernel

theorem checkedPart2Row0861Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0861 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0861 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0861Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0861 : indexedFinalGate seedPart2Row0861 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0861) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0861Mark00, checkedPart2Row0861Mark01, checkedPart2Row0861Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0861

theorem checkedPart2Row0862Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0862 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0862 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0862Mark00]; decide +kernel

theorem checkedPart2Row0862Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0862 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0862 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0862Mark01]; decide +kernel

theorem checkedPart2Row0862Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0862 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0862 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0862Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0862 : indexedFinalGate seedPart2Row0862 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0862) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0862Mark00, checkedPart2Row0862Mark01, checkedPart2Row0862Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0862

theorem checkedPart2Row0863Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0863 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0863 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0863Mark00]; decide +kernel

theorem checkedPart2Row0863Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0863 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0863 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0863Mark01]; decide +kernel

theorem checkedPart2Row0863Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0863 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0863 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0863Mark02]; decide +kernel

theorem checkedPart2Row0863Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0863 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0863 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0863Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0863 : indexedFinalGate seedPart2Row0863 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0863) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0863Mark00, checkedPart2Row0863Mark01, checkedPart2Row0863Mark02, checkedPart2Row0863Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0863

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
