module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0248To0256
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0248Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0248 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0248 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0248Mark00]; decide +kernel

theorem checkedPart1Row0248Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0248 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0248 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0248Mark01]; decide +kernel

theorem checkedPart1Row0248Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0248 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0248 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0248Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0248 : indexedFinalGate seedPart1Row0248 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0248) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0248Mark00, checkedPart1Row0248Mark01, checkedPart1Row0248Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0248

theorem checkedPart1Row0249Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0249 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0249 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0249Mark00]; decide +kernel

theorem checkedPart1Row0249Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0249 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0249 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0249Mark01]; decide +kernel

theorem checkedPart1Row0249Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0249 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0249 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0249Mark02]; decide +kernel

theorem checkedPart1Row0249Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0249 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0249 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0249Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0249 : indexedFinalGate seedPart1Row0249 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0249) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0249Mark00, checkedPart1Row0249Mark01, checkedPart1Row0249Mark02, checkedPart1Row0249Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0249

theorem checkedPart1Row0250Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0250 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0250 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0250Mark00]; decide +kernel

theorem checkedPart1Row0250Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0250 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0250 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0250Mark01]; decide +kernel

theorem checkedPart1Row0250Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0250 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0250 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0250Mark02]; decide +kernel

theorem checkedPart1Row0250Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0250 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0250 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0250Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0250 : indexedFinalGate seedPart1Row0250 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0250) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0250Mark00, checkedPart1Row0250Mark01, checkedPart1Row0250Mark02, checkedPart1Row0250Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0250

theorem checkedPart1Row0251Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0251 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0251 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0251Mark00]; decide +kernel

theorem checkedPart1Row0251Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0251 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0251 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0251Mark01]; decide +kernel

theorem checkedPart1Row0251Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0251 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0251 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0251Mark02]; decide +kernel

theorem checkedPart1Row0251Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0251 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0251 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0251Mark03]; decide +kernel

theorem checkedPart1Row0251Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0251 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0251 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0251Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0251 : indexedFinalGate seedPart1Row0251 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0251) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0251Mark00, checkedPart1Row0251Mark01, checkedPart1Row0251Mark02, checkedPart1Row0251Mark03, checkedPart1Row0251Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0251

theorem checkedPart1Row0252Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0252 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0252 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0252Mark00]; decide +kernel

theorem checkedPart1Row0252Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0252 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0252 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0252Mark01]; decide +kernel

theorem checkedPart1Row0252Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0252 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0252 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0252Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0252 : indexedFinalGate seedPart1Row0252 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0252) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0252Mark00, checkedPart1Row0252Mark01, checkedPart1Row0252Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0252

theorem checkedPart1Row0253Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0253 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0253 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0253Mark00]; decide +kernel

theorem checkedPart1Row0253Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0253 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0253 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0253Mark01]; decide +kernel

theorem checkedPart1Row0253Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0253 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0253 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0253Mark02]; decide +kernel

theorem checkedPart1Row0253Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0253 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0253 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0253Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0253 : indexedFinalGate seedPart1Row0253 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0253) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0253Mark00, checkedPart1Row0253Mark01, checkedPart1Row0253Mark02, checkedPart1Row0253Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0253

theorem checkedPart1Row0254Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0254 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0254 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0254Mark00]; decide +kernel

theorem checkedPart1Row0254Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0254 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0254 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0254Mark01]; decide +kernel

theorem checkedPart1Row0254Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0254 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0254 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0254Mark02]; decide +kernel

theorem checkedPart1Row0254Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0254 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0254 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0254Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0254 : indexedFinalGate seedPart1Row0254 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0254) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0254Mark00, checkedPart1Row0254Mark01, checkedPart1Row0254Mark02, checkedPart1Row0254Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0254

theorem checkedPart1Row0255Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0255 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0255 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0255Mark00]; decide +kernel

theorem checkedPart1Row0255Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0255 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0255 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0255Mark01]; decide +kernel

theorem checkedPart1Row0255Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0255 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0255 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0255Mark02]; decide +kernel

theorem checkedPart1Row0255Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0255 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0255 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0255Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0255 : indexedFinalGate seedPart1Row0255 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0255) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0255Mark00, checkedPart1Row0255Mark01, checkedPart1Row0255Mark02, checkedPart1Row0255Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0255

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
