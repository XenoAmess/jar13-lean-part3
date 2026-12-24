module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0872To0880
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0872Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0872 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0872 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0872Mark00]; decide +kernel

theorem checkedPart2Row0872Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0872 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0872 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0872Mark01]; decide +kernel

theorem checkedPart2Row0872Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0872 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0872 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0872Mark02]; decide +kernel

theorem checkedPart2Row0872Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0872 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0872 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0872Mark03]; decide +kernel

theorem checkedPart2Row0872Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0872 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0872 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0872Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0872 : indexedFinalGate seedPart2Row0872 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0872) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0872Mark00, checkedPart2Row0872Mark01, checkedPart2Row0872Mark02, checkedPart2Row0872Mark03, checkedPart2Row0872Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0872

theorem checkedPart2Row0873Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0873 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0873 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0873Mark00]; decide +kernel

theorem checkedPart2Row0873Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0873 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0873 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0873Mark01]; decide +kernel

theorem checkedPart2Row0873Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0873 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0873 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0873Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0873 : indexedFinalGate seedPart2Row0873 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0873) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0873Mark00, checkedPart2Row0873Mark01, checkedPart2Row0873Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0873

theorem checkedPart2Row0874Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0874 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0874 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0874Mark00]; decide +kernel

theorem checkedPart2Row0874Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0874 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0874 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0874Mark01]; decide +kernel

theorem checkedPart2Row0874Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0874 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0874 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0874Mark02]; decide +kernel

theorem checkedPart2Row0874Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0874 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0874 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0874Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0874 : indexedFinalGate seedPart2Row0874 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0874) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0874Mark00, checkedPart2Row0874Mark01, checkedPart2Row0874Mark02, checkedPart2Row0874Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0874

theorem checkedPart2Row0875Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0875 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0875 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0875Mark00]; decide +kernel

theorem checkedPart2Row0875Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0875 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0875 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0875Mark01]; decide +kernel

theorem checkedPart2Row0875Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0875 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0875 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0875Mark02]; decide +kernel

theorem checkedPart2Row0875Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0875 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0875 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0875Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0875 : indexedFinalGate seedPart2Row0875 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0875) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0875Mark00, checkedPart2Row0875Mark01, checkedPart2Row0875Mark02, checkedPart2Row0875Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0875

theorem checkedPart2Row0876Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0876 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0876 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0876Mark00]; decide +kernel

theorem checkedPart2Row0876Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0876 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0876 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0876Mark01]; decide +kernel

theorem checkedPart2Row0876Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0876 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0876 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0876Mark02]; decide +kernel

theorem checkedPart2Row0876Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0876 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0876 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0876Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0876 : indexedFinalGate seedPart2Row0876 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0876) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0876Mark00, checkedPart2Row0876Mark01, checkedPart2Row0876Mark02, checkedPart2Row0876Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0876

theorem checkedPart2Row0877Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0877 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0877 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0877Mark00]; decide +kernel

theorem checkedPart2Row0877Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0877 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0877 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0877Mark01]; decide +kernel

theorem checkedPart2Row0877Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0877 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0877 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0877Mark02]; decide +kernel

theorem checkedPart2Row0877Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0877 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0877 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0877Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0877 : indexedFinalGate seedPart2Row0877 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0877) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0877Mark00, checkedPart2Row0877Mark01, checkedPart2Row0877Mark02, checkedPart2Row0877Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0877

theorem checkedPart2Row0878Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0878 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0878 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0878Mark00]; decide +kernel

theorem checkedPart2Row0878Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0878 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0878 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0878Mark01]; decide +kernel

theorem checkedPart2Row0878Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0878 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0878 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0878Mark02]; decide +kernel

theorem checkedPart2Row0878Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0878 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0878 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0878Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0878 : indexedFinalGate seedPart2Row0878 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0878) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0878Mark00, checkedPart2Row0878Mark01, checkedPart2Row0878Mark02, checkedPart2Row0878Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0878

theorem checkedPart2Row0879Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0879 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0879 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0879Mark00]; decide +kernel

theorem checkedPart2Row0879Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0879 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0879 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0879Mark01]; decide +kernel

theorem checkedPart2Row0879Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0879 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0879 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0879Mark02]; decide +kernel

theorem checkedPart2Row0879Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0879 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0879 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0879Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0879 : indexedFinalGate seedPart2Row0879 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0879) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0879Mark00, checkedPart2Row0879Mark01, checkedPart2Row0879Mark02, checkedPart2Row0879Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0879

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
