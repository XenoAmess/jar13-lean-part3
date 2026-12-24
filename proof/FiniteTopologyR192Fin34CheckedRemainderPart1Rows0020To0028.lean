module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0020To0028
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0020Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0020 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0020 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0020Mark00]; decide +kernel

theorem checkedPart1Row0020Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0020 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0020 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0020Mark01]; decide +kernel

theorem checkedPart1Row0020Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0020 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0020 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0020Mark02]; decide +kernel

theorem checkedPart1Row0020Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0020 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0020 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0020Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0020 : indexedFinalGate seedPart1Row0020 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0020) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0020Mark00, checkedPart1Row0020Mark01, checkedPart1Row0020Mark02, checkedPart1Row0020Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0020

theorem checkedPart1Row0021Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0021 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0021 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0021Mark00]; decide +kernel

theorem checkedPart1Row0021Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0021 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0021 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0021Mark01]; decide +kernel

theorem checkedPart1Row0021Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0021 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0021 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0021Mark02]; decide +kernel

theorem checkedPart1Row0021Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0021 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0021 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0021Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0021 : indexedFinalGate seedPart1Row0021 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0021) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0021Mark00, checkedPart1Row0021Mark01, checkedPart1Row0021Mark02, checkedPart1Row0021Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0021

theorem checkedPart1Row0022Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0022 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0022 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0022Mark00]; decide +kernel

theorem checkedPart1Row0022Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0022 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0022 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0022Mark01]; decide +kernel

theorem checkedPart1Row0022Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0022 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0022 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0022Mark02]; decide +kernel

theorem checkedPart1Row0022Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0022 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0022 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0022Mark03]; decide +kernel

theorem checkedPart1Row0022Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0022 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0022 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0022Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0022 : indexedFinalGate seedPart1Row0022 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0022) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0022Mark00, checkedPart1Row0022Mark01, checkedPart1Row0022Mark02, checkedPart1Row0022Mark03, checkedPart1Row0022Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0022

theorem checkedPart1Row0023Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0023 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0023 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0023Mark00]; decide +kernel

theorem checkedPart1Row0023Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0023 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0023 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0023Mark01]; decide +kernel

theorem checkedPart1Row0023Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0023 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0023 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0023Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0023 : indexedFinalGate seedPart1Row0023 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0023) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0023Mark00, checkedPart1Row0023Mark01, checkedPart1Row0023Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0023

theorem checkedPart1Row0024Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0024 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0024 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0024Mark00]; decide +kernel

theorem checkedPart1Row0024Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0024 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0024 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0024Mark01]; decide +kernel

theorem checkedPart1Row0024Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0024 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0024 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0024Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0024 : indexedFinalGate seedPart1Row0024 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0024) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0024Mark00, checkedPart1Row0024Mark01, checkedPart1Row0024Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0024

theorem checkedPart1Row0025Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0025 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0025 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0025Mark00]; decide +kernel

theorem checkedPart1Row0025Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0025 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0025 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0025Mark01]; decide +kernel

theorem checkedPart1Row0025Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0025 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0025 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0025Mark02]; decide +kernel

theorem checkedPart1Row0025Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0025 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0025 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0025Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0025 : indexedFinalGate seedPart1Row0025 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0025) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0025Mark00, checkedPart1Row0025Mark01, checkedPart1Row0025Mark02, checkedPart1Row0025Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0025

theorem checkedPart1Row0026Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0026 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0026 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0026Mark00]; decide +kernel

theorem checkedPart1Row0026Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0026 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0026 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0026Mark01]; decide +kernel

theorem checkedPart1Row0026Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0026 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0026 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0026Mark02]; decide +kernel

theorem checkedPart1Row0026Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0026 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0026 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0026Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0026 : indexedFinalGate seedPart1Row0026 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0026) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0026Mark00, checkedPart1Row0026Mark01, checkedPart1Row0026Mark02, checkedPart1Row0026Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0026

theorem checkedPart1Row0027Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0027 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0027 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0027Mark00]; decide +kernel

theorem checkedPart1Row0027Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0027 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0027 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0027Mark01]; decide +kernel

theorem checkedPart1Row0027Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0027 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0027 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0027Mark02]; decide +kernel

theorem checkedPart1Row0027Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0027 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0027 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0027Mark03]; decide +kernel

theorem checkedPart1Row0027Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0027 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0027 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0027Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0027 : indexedFinalGate seedPart1Row0027 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0027) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0027Mark00, checkedPart1Row0027Mark01, checkedPart1Row0027Mark02, checkedPart1Row0027Mark03, checkedPart1Row0027Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0027

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
