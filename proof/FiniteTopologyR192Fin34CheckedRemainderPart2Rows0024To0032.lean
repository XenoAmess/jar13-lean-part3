module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0024To0032
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0024Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0024 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0024 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0024Mark00]; decide +kernel

theorem checkedPart2Row0024Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0024 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0024 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0024Mark01]; decide +kernel

theorem checkedPart2Row0024Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0024 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0024 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0024Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0024 : indexedFinalGate seedPart2Row0024 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0024) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0024Mark00, checkedPart2Row0024Mark01, checkedPart2Row0024Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0024

theorem checkedPart2Row0025Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0025 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0025 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0025Mark00]; decide +kernel

theorem checkedPart2Row0025Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0025 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0025 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0025Mark01]; decide +kernel

theorem checkedPart2Row0025Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0025 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0025 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0025Mark02]; decide +kernel

theorem checkedPart2Row0025Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0025 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0025 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0025Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0025 : indexedFinalGate seedPart2Row0025 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0025) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0025Mark00, checkedPart2Row0025Mark01, checkedPart2Row0025Mark02, checkedPart2Row0025Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0025

theorem checkedPart2Row0026Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0026 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0026 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0026Mark00]; decide +kernel

theorem checkedPart2Row0026Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0026 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0026 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0026Mark01]; decide +kernel

theorem checkedPart2Row0026Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0026 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0026 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0026Mark02]; decide +kernel

theorem checkedPart2Row0026Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0026 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0026 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0026Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0026 : indexedFinalGate seedPart2Row0026 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0026) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0026Mark00, checkedPart2Row0026Mark01, checkedPart2Row0026Mark02, checkedPart2Row0026Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0026

theorem checkedPart2Row0027Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0027 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0027 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0027Mark00]; decide +kernel

theorem checkedPart2Row0027Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0027 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0027 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0027Mark01]; decide +kernel

theorem checkedPart2Row0027Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0027 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0027 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0027Mark02]; decide +kernel

theorem checkedPart2Row0027Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0027 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0027 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0027Mark03]; decide +kernel

theorem checkedPart2Row0027Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0027 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0027 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0027Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0027 : indexedFinalGate seedPart2Row0027 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0027) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0027Mark00, checkedPart2Row0027Mark01, checkedPart2Row0027Mark02, checkedPart2Row0027Mark03, checkedPart2Row0027Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0027

theorem checkedPart2Row0028Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0028 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0028 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0028Mark00]; decide +kernel

theorem checkedPart2Row0028Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0028 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0028 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0028Mark01]; decide +kernel

theorem checkedPart2Row0028Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0028 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0028 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0028Mark02]; decide +kernel

theorem checkedPart2Row0028Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0028 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0028 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0028Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0028 : indexedFinalGate seedPart2Row0028 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0028) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0028Mark00, checkedPart2Row0028Mark01, checkedPart2Row0028Mark02, checkedPart2Row0028Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0028

theorem checkedPart2Row0029Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0029 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0029 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0029Mark00]; decide +kernel

theorem checkedPart2Row0029Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0029 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0029 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0029Mark01]; decide +kernel

theorem checkedPart2Row0029Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0029 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0029 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0029Mark02]; decide +kernel

theorem checkedPart2Row0029Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0029 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0029 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0029Mark03]; decide +kernel

theorem checkedPart2Row0029Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0029 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0029 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0029Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0029 : indexedFinalGate seedPart2Row0029 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0029) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0029Mark00, checkedPart2Row0029Mark01, checkedPart2Row0029Mark02, checkedPart2Row0029Mark03, checkedPart2Row0029Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0029

theorem checkedPart2Row0030Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0030 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0030 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0030Mark00]; decide +kernel

theorem checkedPart2Row0030Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0030 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0030 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0030Mark01]; decide +kernel

theorem checkedPart2Row0030Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0030 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0030 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0030Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0030 : indexedFinalGate seedPart2Row0030 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0030) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0030Mark00, checkedPart2Row0030Mark01, checkedPart2Row0030Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0030

theorem checkedPart2Row0031Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0031 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0031 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0031Mark00]; decide +kernel

theorem checkedPart2Row0031Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0031 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0031 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0031Mark01]; decide +kernel

theorem checkedPart2Row0031Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0031 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0031 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0031Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0031 : indexedFinalGate seedPart2Row0031 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0031) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0031Mark00, checkedPart2Row0031Mark01, checkedPart2Row0031Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0031

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
