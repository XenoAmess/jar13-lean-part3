module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1024To1032
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1024Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1024 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1024 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1024Mark01]; decide +kernel

theorem checkedPart2Row1024Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1024 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1024 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1024Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1024 : indexedFinalGate seedPart2Row1024 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1024) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1024Mark01, checkedPart2Row1024Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1024

theorem checkedPart2Row1025Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1025 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1025 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1025Mark00]; decide +kernel

theorem checkedPart2Row1025Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1025 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1025 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1025Mark01]; decide +kernel

theorem checkedPart2Row1025Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1025 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1025 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1025Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1025 : indexedFinalGate seedPart2Row1025 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1025) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1025Mark00, checkedPart2Row1025Mark01, checkedPart2Row1025Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1025

theorem checkedPart2Row1026Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1026 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1026 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1026Mark01]; decide +kernel

theorem checkedPart2Row1026Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1026 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1026 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1026Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1026 : indexedFinalGate seedPart2Row1026 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1026) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1026Mark01, checkedPart2Row1026Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1026

theorem checkedPart2Row1027Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1027 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1027 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1027Mark00]; decide +kernel

theorem checkedPart2Row1027Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1027 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1027 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1027Mark01]; decide +kernel

theorem checkedPart2Row1027Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1027 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1027 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1027Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1027 : indexedFinalGate seedPart2Row1027 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1027) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1027Mark00, checkedPart2Row1027Mark01, checkedPart2Row1027Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1027

theorem checkedPart2Row1028Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1028 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1028 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1028Mark01]; decide +kernel

theorem checkedPart2Row1028Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1028 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1028 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1028Mark02]; decide +kernel

theorem checkedPart2Row1028Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1028 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1028 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1028Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1028 : indexedFinalGate seedPart2Row1028 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1028) =
      ([1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1028Mark01, checkedPart2Row1028Mark02, checkedPart2Row1028Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1028

theorem checkedPart2Row1029Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1029 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1029 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1029Mark00]; decide +kernel

theorem checkedPart2Row1029Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1029 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1029 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1029Mark01]; decide +kernel

theorem checkedPart2Row1029Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1029 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1029 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1029Mark02]; decide +kernel

theorem checkedPart2Row1029Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1029 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1029 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1029Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1029 : indexedFinalGate seedPart2Row1029 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1029) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1029Mark00, checkedPart2Row1029Mark01, checkedPart2Row1029Mark02, checkedPart2Row1029Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1029

theorem checkedPart2Row1030Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1030 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1030 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1030Mark01]; decide +kernel

theorem checkedPart2Row1030Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1030 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1030 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1030Mark02]; decide +kernel

theorem checkedPart2Row1030Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1030 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1030 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1030Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1030 : indexedFinalGate seedPart2Row1030 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1030) =
      ([1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1030Mark01, checkedPart2Row1030Mark02, checkedPart2Row1030Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1030

theorem checkedPart2Row1031Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1031 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1031 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1031Mark00]; decide +kernel

theorem checkedPart2Row1031Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1031 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1031 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1031Mark01]; decide +kernel

theorem checkedPart2Row1031Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1031 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1031 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1031Mark02]; decide +kernel

theorem checkedPart2Row1031Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1031 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1031 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1031Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1031 : indexedFinalGate seedPart2Row1031 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1031) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1031Mark00, checkedPart2Row1031Mark01, checkedPart2Row1031Mark02, checkedPart2Row1031Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1031

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
