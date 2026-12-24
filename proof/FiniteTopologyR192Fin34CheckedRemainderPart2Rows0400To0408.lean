module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0400To0408
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0400Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0400 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0400 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0400Mark00]; decide +kernel

theorem checkedPart2Row0400Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0400 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0400 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0400Mark01]; decide +kernel

theorem checkedPart2Row0400Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0400 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0400 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0400Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0400 : indexedFinalGate seedPart2Row0400 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0400) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0400Mark00, checkedPart2Row0400Mark01, checkedPart2Row0400Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0400

theorem checkedPart2Row0401Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0401 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0401 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0401Mark00]; decide +kernel

theorem checkedPart2Row0401Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0401 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0401 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0401Mark01]; decide +kernel

theorem checkedPart2Row0401Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0401 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0401 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0401Mark02]; decide +kernel

theorem checkedPart2Row0401Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0401 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0401 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0401Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0401 : indexedFinalGate seedPart2Row0401 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0401) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0401Mark00, checkedPart2Row0401Mark01, checkedPart2Row0401Mark02, checkedPart2Row0401Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0401

theorem checkedPart2Row0402Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0402 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0402 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0402Mark00]; decide +kernel

theorem checkedPart2Row0402Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0402 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0402 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0402Mark01]; decide +kernel

theorem checkedPart2Row0402Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0402 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0402 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0402Mark02]; decide +kernel

theorem checkedPart2Row0402Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0402 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0402 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0402Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0402 : indexedFinalGate seedPart2Row0402 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0402) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0402Mark00, checkedPart2Row0402Mark01, checkedPart2Row0402Mark02, checkedPart2Row0402Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0402

theorem checkedPart2Row0403Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0403 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0403 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0403Mark00]; decide +kernel

theorem checkedPart2Row0403Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0403 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0403 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0403Mark01]; decide +kernel

theorem checkedPart2Row0403Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0403 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0403 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0403Mark02]; decide +kernel

theorem checkedPart2Row0403Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0403 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0403 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0403Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0403 : indexedFinalGate seedPart2Row0403 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0403) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0403Mark00, checkedPart2Row0403Mark01, checkedPart2Row0403Mark02, checkedPart2Row0403Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0403

theorem checkedPart2Row0404Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0404 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0404 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0404Mark00]; decide +kernel

theorem checkedPart2Row0404Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0404 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0404 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0404Mark01]; decide +kernel

theorem checkedPart2Row0404Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0404 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0404 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0404Mark02]; decide +kernel

theorem checkedPart2Row0404Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0404 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0404 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0404Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0404 : indexedFinalGate seedPart2Row0404 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0404) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0404Mark00, checkedPart2Row0404Mark01, checkedPart2Row0404Mark02, checkedPart2Row0404Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0404

theorem checkedPart2Row0405Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0405 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0405 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0405Mark00]; decide +kernel

theorem checkedPart2Row0405Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0405 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0405 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0405Mark01]; decide +kernel

theorem checkedPart2Row0405Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0405 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0405 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0405Mark02]; decide +kernel

theorem checkedPart2Row0405Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0405 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0405 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0405Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0405 : indexedFinalGate seedPart2Row0405 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0405) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0405Mark00, checkedPart2Row0405Mark01, checkedPart2Row0405Mark02, checkedPart2Row0405Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0405

theorem checkedPart2Row0406Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0406 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0406 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0406Mark00]; decide +kernel

theorem checkedPart2Row0406Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0406 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0406 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0406Mark01]; decide +kernel

theorem checkedPart2Row0406Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0406 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0406 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0406Mark02]; decide +kernel

theorem checkedPart2Row0406Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0406 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0406 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0406Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0406 : indexedFinalGate seedPart2Row0406 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0406) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0406Mark00, checkedPart2Row0406Mark01, checkedPart2Row0406Mark02, checkedPart2Row0406Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0406

theorem checkedPart2Row0407Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0407 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0407 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0407Mark00]; decide +kernel

theorem checkedPart2Row0407Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0407 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0407 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0407Mark01]; decide +kernel

theorem checkedPart2Row0407Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0407 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0407 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0407Mark02]; decide +kernel

theorem checkedPart2Row0407Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0407 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0407 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0407Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0407 : indexedFinalGate seedPart2Row0407 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0407) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0407Mark00, checkedPart2Row0407Mark01, checkedPart2Row0407Mark02, checkedPart2Row0407Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0407

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
