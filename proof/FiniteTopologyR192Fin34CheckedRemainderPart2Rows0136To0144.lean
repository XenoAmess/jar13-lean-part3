module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0136To0144
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0136Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0136 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0136 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0136Mark00]; decide +kernel

theorem checkedPart2Row0136Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0136 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0136 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0136Mark01]; decide +kernel

theorem checkedPart2Row0136Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0136 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0136 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0136Mark02]; decide +kernel

theorem checkedPart2Row0136Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0136 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0136 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0136Mark03]; decide +kernel

theorem checkedPart2Row0136Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0136 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0136 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0136Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0136 : indexedFinalGate seedPart2Row0136 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0136) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0136Mark00, checkedPart2Row0136Mark01, checkedPart2Row0136Mark02, checkedPart2Row0136Mark03, checkedPart2Row0136Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0136

theorem checkedPart2Row0137Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0137 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0137 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0137Mark00]; decide +kernel

theorem checkedPart2Row0137Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0137 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0137 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0137Mark01]; decide +kernel

theorem checkedPart2Row0137Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0137 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0137 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0137Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0137 : indexedFinalGate seedPart2Row0137 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0137) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0137Mark00, checkedPart2Row0137Mark01, checkedPart2Row0137Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0137

theorem checkedPart2Row0138Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0138 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0138 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0138Mark00]; decide +kernel

theorem checkedPart2Row0138Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0138 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0138 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0138Mark01]; decide +kernel

theorem checkedPart2Row0138Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0138 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0138 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0138Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0138 : indexedFinalGate seedPart2Row0138 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0138) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0138Mark00, checkedPart2Row0138Mark01, checkedPart2Row0138Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0138

theorem checkedPart2Row0139Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0139 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0139 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0139Mark00]; decide +kernel

theorem checkedPart2Row0139Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0139 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0139 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0139Mark01]; decide +kernel

theorem checkedPart2Row0139Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0139 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0139 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0139Mark02]; decide +kernel

theorem checkedPart2Row0139Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0139 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0139 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0139Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0139 : indexedFinalGate seedPart2Row0139 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0139) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0139Mark00, checkedPart2Row0139Mark01, checkedPart2Row0139Mark02, checkedPart2Row0139Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0139

theorem checkedPart2Row0140Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0140 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0140 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0140Mark00]; decide +kernel

theorem checkedPart2Row0140Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0140 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0140 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0140Mark01]; decide +kernel

theorem checkedPart2Row0140Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0140 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0140 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0140Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0140 : indexedFinalGate seedPart2Row0140 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0140) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0140Mark00, checkedPart2Row0140Mark01, checkedPart2Row0140Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0140

theorem checkedPart2Row0141Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0141 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0141 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0141Mark00]; decide +kernel

theorem checkedPart2Row0141Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0141 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0141 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0141Mark01]; decide +kernel

theorem checkedPart2Row0141Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0141 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0141 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0141Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0141 : indexedFinalGate seedPart2Row0141 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0141) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0141Mark00, checkedPart2Row0141Mark01, checkedPart2Row0141Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0141

theorem checkedPart2Row0142Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0142 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0142 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0142Mark00]; decide +kernel

theorem checkedPart2Row0142Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0142 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0142 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0142Mark01]; decide +kernel

theorem checkedPart2Row0142Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0142 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0142 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0142Mark02]; decide +kernel

theorem checkedPart2Row0142Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0142 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0142 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0142Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0142 : indexedFinalGate seedPart2Row0142 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0142) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0142Mark00, checkedPart2Row0142Mark01, checkedPart2Row0142Mark02, checkedPart2Row0142Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0142

theorem checkedPart2Row0143Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0143 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0143 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0143Mark00]; decide +kernel

theorem checkedPart2Row0143Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0143 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0143 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0143Mark01]; decide +kernel

theorem checkedPart2Row0143Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0143 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0143 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0143Mark02]; decide +kernel

theorem checkedPart2Row0143Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0143 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0143 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0143Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0143 : indexedFinalGate seedPart2Row0143 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0143) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0143Mark00, checkedPart2Row0143Mark01, checkedPart2Row0143Mark02, checkedPart2Row0143Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0143

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
