module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0080To0088
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0080Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0080 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0080 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0080Mark00]; decide +kernel

theorem checkedPart2Row0080Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0080 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0080 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0080Mark01]; decide +kernel

theorem checkedPart2Row0080Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0080 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0080 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0080Mark02]; decide +kernel

theorem checkedPart2Row0080Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0080 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0080 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0080Mark03]; decide +kernel

theorem checkedPart2Row0080Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0080 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0080 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0080Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0080 : indexedFinalGate seedPart2Row0080 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0080) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0080Mark00, checkedPart2Row0080Mark01, checkedPart2Row0080Mark02, checkedPart2Row0080Mark03, checkedPart2Row0080Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0080

theorem checkedPart2Row0081Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0081 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0081 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0081Mark00]; decide +kernel

theorem checkedPart2Row0081Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0081 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0081 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0081Mark01]; decide +kernel

theorem checkedPart2Row0081Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0081 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0081 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0081Mark02]; decide +kernel

theorem checkedPart2Row0081Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0081 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0081 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0081Mark03]; decide +kernel

theorem checkedPart2Row0081Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0081 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0081 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0081Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0081 : indexedFinalGate seedPart2Row0081 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0081) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0081Mark00, checkedPart2Row0081Mark01, checkedPart2Row0081Mark02, checkedPart2Row0081Mark03, checkedPart2Row0081Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0081

theorem checkedPart2Row0082Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0082 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0082 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0082Mark00]; decide +kernel

theorem checkedPart2Row0082Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0082 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0082 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0082Mark01]; decide +kernel

theorem checkedPart2Row0082Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0082 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0082 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0082Mark02]; decide +kernel

theorem checkedPart2Row0082Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0082 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0082 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0082Mark03]; decide +kernel

theorem checkedPart2Row0082Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0082 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0082 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0082Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0082 : indexedFinalGate seedPart2Row0082 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0082) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0082Mark00, checkedPart2Row0082Mark01, checkedPart2Row0082Mark02, checkedPart2Row0082Mark03, checkedPart2Row0082Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0082

theorem checkedPart2Row0083Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0083 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0083 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0083Mark00]; decide +kernel

theorem checkedPart2Row0083Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0083 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0083 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0083Mark01]; decide +kernel

theorem checkedPart2Row0083Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0083 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0083 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0083Mark02]; decide +kernel

theorem checkedPart2Row0083Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0083 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0083 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0083Mark03]; decide +kernel

theorem checkedPart2Row0083Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0083 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0083 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0083Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0083 : indexedFinalGate seedPart2Row0083 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0083) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0083Mark00, checkedPart2Row0083Mark01, checkedPart2Row0083Mark02, checkedPart2Row0083Mark03, checkedPart2Row0083Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0083

theorem checkedPart2Row0084Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0084 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0084 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0084Mark00]; decide +kernel

theorem checkedPart2Row0084Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0084 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0084 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0084Mark01]; decide +kernel

theorem checkedPart2Row0084Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0084 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0084 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0084Mark02]; decide +kernel

theorem checkedPart2Row0084Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0084 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0084 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0084Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0084 : indexedFinalGate seedPart2Row0084 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0084) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0084Mark00, checkedPart2Row0084Mark01, checkedPart2Row0084Mark02, checkedPart2Row0084Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0084

theorem checkedPart2Row0085Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0085 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0085 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0085Mark00]; decide +kernel

theorem checkedPart2Row0085Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0085 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0085 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0085Mark01]; decide +kernel

theorem checkedPart2Row0085Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0085 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0085 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0085Mark02]; decide +kernel

theorem checkedPart2Row0085Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0085 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0085 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0085Mark03]; decide +kernel

theorem checkedPart2Row0085Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0085 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0085 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0085Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0085 : indexedFinalGate seedPart2Row0085 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0085) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0085Mark00, checkedPart2Row0085Mark01, checkedPart2Row0085Mark02, checkedPart2Row0085Mark03, checkedPart2Row0085Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0085

theorem checkedPart2Row0086Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0086 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0086 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0086Mark00]; decide +kernel

theorem checkedPart2Row0086Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0086 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0086 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0086Mark01]; decide +kernel

theorem checkedPart2Row0086Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0086 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0086 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0086Mark02]; decide +kernel

theorem checkedPart2Row0086Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0086 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0086 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0086Mark03]; decide +kernel

theorem checkedPart2Row0086Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0086 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0086 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0086Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0086 : indexedFinalGate seedPart2Row0086 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0086) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0086Mark00, checkedPart2Row0086Mark01, checkedPart2Row0086Mark02, checkedPart2Row0086Mark03, checkedPart2Row0086Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0086

theorem checkedPart2Row0087Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0087 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0087 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0087Mark00]; decide +kernel

theorem checkedPart2Row0087Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0087 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0087 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0087Mark01]; decide +kernel

theorem checkedPart2Row0087Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0087 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0087 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0087Mark02]; decide +kernel

theorem checkedPart2Row0087Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0087 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0087 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0087Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0087 : indexedFinalGate seedPart2Row0087 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0087) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0087Mark00, checkedPart2Row0087Mark01, checkedPart2Row0087Mark02, checkedPart2Row0087Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0087

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
