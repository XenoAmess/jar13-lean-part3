module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0248To0256
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0248Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0248 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0248 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0248Mark00]; decide +kernel

theorem checkedPart2Row0248Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0248 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0248 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0248Mark01]; decide +kernel

theorem checkedPart2Row0248Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0248 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0248 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0248Mark02]; decide +kernel

theorem checkedPart2Row0248Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0248 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0248 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0248Mark03]; decide +kernel

theorem checkedPart2Row0248Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0248 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0248 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0248Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0248 : indexedFinalGate seedPart2Row0248 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0248) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0248Mark00, checkedPart2Row0248Mark01, checkedPart2Row0248Mark02, checkedPart2Row0248Mark03, checkedPart2Row0248Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0248

theorem checkedPart2Row0249Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0249 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0249 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0249Mark00]; decide +kernel

theorem checkedPart2Row0249Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0249 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0249 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0249Mark01]; decide +kernel

theorem checkedPart2Row0249Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0249 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0249 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0249Mark02]; decide +kernel

theorem checkedPart2Row0249Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0249 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0249 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0249Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0249 : indexedFinalGate seedPart2Row0249 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0249) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0249Mark00, checkedPart2Row0249Mark01, checkedPart2Row0249Mark02, checkedPart2Row0249Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0249

theorem checkedPart2Row0250Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0250 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0250 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0250Mark00]; decide +kernel

theorem checkedPart2Row0250Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0250 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0250 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0250Mark01]; decide +kernel

theorem checkedPart2Row0250Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0250 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0250 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0250Mark02]; decide +kernel

theorem checkedPart2Row0250Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0250 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0250 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0250Mark03]; decide +kernel

theorem checkedPart2Row0250Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0250 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0250 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0250Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0250 : indexedFinalGate seedPart2Row0250 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0250) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0250Mark00, checkedPart2Row0250Mark01, checkedPart2Row0250Mark02, checkedPart2Row0250Mark03, checkedPart2Row0250Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0250

theorem checkedPart2Row0251Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0251 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0251 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0251Mark00]; decide +kernel

theorem checkedPart2Row0251Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0251 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0251 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0251Mark01]; decide +kernel

theorem checkedPart2Row0251Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0251 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0251 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0251Mark02]; decide +kernel

theorem checkedPart2Row0251Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0251 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0251 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0251Mark03]; decide +kernel

theorem checkedPart2Row0251Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0251 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0251 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0251Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0251 : indexedFinalGate seedPart2Row0251 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0251) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0251Mark00, checkedPart2Row0251Mark01, checkedPart2Row0251Mark02, checkedPart2Row0251Mark03, checkedPart2Row0251Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0251

theorem checkedPart2Row0252Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0252 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0252 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0252Mark00]; decide +kernel

theorem checkedPart2Row0252Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0252 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0252 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0252Mark01]; decide +kernel

theorem checkedPart2Row0252Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0252 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0252 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0252Mark02]; decide +kernel

theorem checkedPart2Row0252Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0252 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0252 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0252Mark03]; decide +kernel

theorem checkedPart2Row0252Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0252 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0252 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0252Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0252 : indexedFinalGate seedPart2Row0252 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0252) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0252Mark00, checkedPart2Row0252Mark01, checkedPart2Row0252Mark02, checkedPart2Row0252Mark03, checkedPart2Row0252Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0252

theorem checkedPart2Row0253Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0253 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0253 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0253Mark00]; decide +kernel

theorem checkedPart2Row0253Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0253 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0253 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0253Mark01]; decide +kernel

theorem checkedPart2Row0253Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0253 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0253 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0253Mark02]; decide +kernel

theorem checkedPart2Row0253Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0253 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0253 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0253Mark03]; decide +kernel

theorem checkedPart2Row0253Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0253 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0253 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0253Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0253 : indexedFinalGate seedPart2Row0253 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0253) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0253Mark00, checkedPart2Row0253Mark01, checkedPart2Row0253Mark02, checkedPart2Row0253Mark03, checkedPart2Row0253Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0253

theorem checkedPart2Row0254Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0254 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0254 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0254Mark00]; decide +kernel

theorem checkedPart2Row0254Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0254 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0254 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0254Mark01]; decide +kernel

theorem checkedPart2Row0254Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0254 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0254 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0254Mark02]; decide +kernel

theorem checkedPart2Row0254Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0254 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0254 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0254Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0254 : indexedFinalGate seedPart2Row0254 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0254) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0254Mark00, checkedPart2Row0254Mark01, checkedPart2Row0254Mark02, checkedPart2Row0254Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0254

theorem checkedPart2Row0255Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0255 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0255 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0255Mark00]; decide +kernel

theorem checkedPart2Row0255Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0255 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0255 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0255Mark01]; decide +kernel

theorem checkedPart2Row0255Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0255 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0255 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0255Mark02]; decide +kernel

theorem checkedPart2Row0255Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0255 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0255 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0255Mark03]; decide +kernel

theorem checkedPart2Row0255Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0255 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0255 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0255Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0255 : indexedFinalGate seedPart2Row0255 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0255) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0255Mark00, checkedPart2Row0255Mark01, checkedPart2Row0255Mark02, checkedPart2Row0255Mark03, checkedPart2Row0255Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0255

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
