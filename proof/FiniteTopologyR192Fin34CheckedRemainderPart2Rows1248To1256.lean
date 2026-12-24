module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1248To1256
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1248Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1248 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1248 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1248Mark00]; decide +kernel

theorem checkedPart2Row1248Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1248 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1248 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1248Mark01]; decide +kernel

theorem checkedPart2Row1248Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1248 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1248 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1248Mark02]; decide +kernel

theorem checkedPart2Row1248Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1248 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1248 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1248Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1248 : indexedFinalGate seedPart2Row1248 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1248) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1248Mark00, checkedPart2Row1248Mark01, checkedPart2Row1248Mark02, checkedPart2Row1248Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1248

theorem checkedPart2Row1249Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1249 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1249 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1249Mark00]; decide +kernel

theorem checkedPart2Row1249Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1249 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1249 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1249Mark01]; decide +kernel

theorem checkedPart2Row1249Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1249 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1249 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1249Mark02]; decide +kernel

theorem checkedPart2Row1249Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1249 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1249 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1249Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1249 : indexedFinalGate seedPart2Row1249 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1249) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1249Mark00, checkedPart2Row1249Mark01, checkedPart2Row1249Mark02, checkedPart2Row1249Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1249

theorem checkedPart2Row1250Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1250 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1250 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1250Mark00]; decide +kernel

theorem checkedPart2Row1250Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1250 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1250 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1250Mark01]; decide +kernel

theorem checkedPart2Row1250Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1250 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1250 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1250Mark02]; decide +kernel

theorem checkedPart2Row1250Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1250 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1250 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1250Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1250 : indexedFinalGate seedPart2Row1250 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1250) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1250Mark00, checkedPart2Row1250Mark01, checkedPart2Row1250Mark02, checkedPart2Row1250Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1250

theorem checkedPart2Row1251Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1251 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1251 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1251Mark00]; decide +kernel

theorem checkedPart2Row1251Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1251 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1251 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1251Mark01]; decide +kernel

theorem checkedPart2Row1251Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1251 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1251 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1251Mark02]; decide +kernel

theorem checkedPart2Row1251Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1251 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1251 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1251Mark03]; decide +kernel

theorem checkedPart2Row1251Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1251 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1251 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1251Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1251 : indexedFinalGate seedPart2Row1251 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1251) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1251Mark00, checkedPart2Row1251Mark01, checkedPart2Row1251Mark02, checkedPart2Row1251Mark03, checkedPart2Row1251Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1251

theorem checkedPart2Row1252Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1252 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1252 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1252Mark00]; decide +kernel

theorem checkedPart2Row1252Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1252 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1252 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1252Mark01]; decide +kernel

theorem checkedPart2Row1252Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1252 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1252 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1252Mark02]; decide +kernel

theorem checkedPart2Row1252Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1252 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1252 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1252Mark03]; decide +kernel

theorem checkedPart2Row1252Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1252 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1252 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1252Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1252 : indexedFinalGate seedPart2Row1252 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1252) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1252Mark00, checkedPart2Row1252Mark01, checkedPart2Row1252Mark02, checkedPart2Row1252Mark03, checkedPart2Row1252Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1252

theorem checkedPart2Row1253Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1253 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1253 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1253Mark00]; decide +kernel

theorem checkedPart2Row1253Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1253 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1253 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1253Mark01]; decide +kernel

theorem checkedPart2Row1253Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1253 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1253 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1253Mark02]; decide +kernel

theorem checkedPart2Row1253Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1253 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1253 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1253Mark03]; decide +kernel

theorem checkedPart2Row1253Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1253 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1253 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1253Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1253 : indexedFinalGate seedPart2Row1253 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1253) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1253Mark00, checkedPart2Row1253Mark01, checkedPart2Row1253Mark02, checkedPart2Row1253Mark03, checkedPart2Row1253Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1253

theorem checkedPart2Row1254Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1254 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1254 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1254Mark00]; decide +kernel

theorem checkedPart2Row1254Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1254 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1254 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1254Mark01]; decide +kernel

theorem checkedPart2Row1254Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1254 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1254 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1254Mark02]; decide +kernel

theorem checkedPart2Row1254Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1254 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1254 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1254Mark03]; decide +kernel

theorem checkedPart2Row1254Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1254 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1254 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1254Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1254 : indexedFinalGate seedPart2Row1254 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1254) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1254Mark00, checkedPart2Row1254Mark01, checkedPart2Row1254Mark02, checkedPart2Row1254Mark03, checkedPart2Row1254Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1254

theorem checkedPart2Row1255Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1255 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1255 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1255Mark00]; decide +kernel

theorem checkedPart2Row1255Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1255 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1255 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1255Mark01]; decide +kernel

theorem checkedPart2Row1255Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1255 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1255 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1255Mark02]; decide +kernel

theorem checkedPart2Row1255Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1255 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1255 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1255Mark03]; decide +kernel

theorem checkedPart2Row1255Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1255 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1255 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1255Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1255 : indexedFinalGate seedPart2Row1255 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1255) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1255Mark00, checkedPart2Row1255Mark01, checkedPart2Row1255Mark02, checkedPart2Row1255Mark03, checkedPart2Row1255Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1255

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
