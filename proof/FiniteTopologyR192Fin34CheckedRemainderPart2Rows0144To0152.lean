module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0144To0152
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0144Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0144 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0144 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0144Mark00]; decide +kernel

theorem checkedPart2Row0144Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0144 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0144 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0144Mark01]; decide +kernel

theorem checkedPart2Row0144Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0144 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0144 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0144Mark02]; decide +kernel

theorem checkedPart2Row0144Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0144 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0144 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0144Mark03]; decide +kernel

theorem checkedPart2Row0144Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0144 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0144 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0144Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0144 : indexedFinalGate seedPart2Row0144 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0144) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0144Mark00, checkedPart2Row0144Mark01, checkedPart2Row0144Mark02, checkedPart2Row0144Mark03, checkedPart2Row0144Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0144

theorem checkedPart2Row0145Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0145 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0145 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0145Mark00]; decide +kernel

theorem checkedPart2Row0145Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0145 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0145 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0145Mark01]; decide +kernel

theorem checkedPart2Row0145Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0145 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0145 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0145Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0145 : indexedFinalGate seedPart2Row0145 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0145) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0145Mark00, checkedPart2Row0145Mark01, checkedPart2Row0145Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0145

theorem checkedPart2Row0146Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0146 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0146 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0146Mark00]; decide +kernel

theorem checkedPart2Row0146Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0146 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0146 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0146Mark01]; decide +kernel

theorem checkedPart2Row0146Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0146 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0146 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0146Mark02]; decide +kernel

theorem checkedPart2Row0146Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0146 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0146 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0146Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0146 : indexedFinalGate seedPart2Row0146 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0146) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0146Mark00, checkedPart2Row0146Mark01, checkedPart2Row0146Mark02, checkedPart2Row0146Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0146

theorem checkedPart2Row0147Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0147 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0147 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0147Mark00]; decide +kernel

theorem checkedPart2Row0147Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0147 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0147 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0147Mark01]; decide +kernel

theorem checkedPart2Row0147Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0147 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0147 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0147Mark02]; decide +kernel

theorem checkedPart2Row0147Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0147 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0147 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0147Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0147 : indexedFinalGate seedPart2Row0147 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0147) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0147Mark00, checkedPart2Row0147Mark01, checkedPart2Row0147Mark02, checkedPart2Row0147Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0147

theorem checkedPart2Row0148Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0148 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0148 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0148Mark00]; decide +kernel

theorem checkedPart2Row0148Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0148 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0148 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0148Mark01]; decide +kernel

theorem checkedPart2Row0148Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0148 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0148 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0148Mark02]; decide +kernel

theorem checkedPart2Row0148Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0148 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0148 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0148Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0148 : indexedFinalGate seedPart2Row0148 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0148) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0148Mark00, checkedPart2Row0148Mark01, checkedPart2Row0148Mark02, checkedPart2Row0148Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0148

theorem checkedPart2Row0149Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0149 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0149 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0149Mark00]; decide +kernel

theorem checkedPart2Row0149Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0149 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0149 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0149Mark01]; decide +kernel

theorem checkedPart2Row0149Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0149 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0149 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0149Mark02]; decide +kernel

theorem checkedPart2Row0149Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0149 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0149 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0149Mark03]; decide +kernel

theorem checkedPart2Row0149Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0149 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0149 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0149Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0149 : indexedFinalGate seedPart2Row0149 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0149) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0149Mark00, checkedPart2Row0149Mark01, checkedPart2Row0149Mark02, checkedPart2Row0149Mark03, checkedPart2Row0149Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0149

theorem checkedPart2Row0150Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0150 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0150 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0150Mark00]; decide +kernel

theorem checkedPart2Row0150Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0150 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0150 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0150Mark01]; decide +kernel

theorem checkedPart2Row0150Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0150 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0150 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0150Mark02]; decide +kernel

theorem checkedPart2Row0150Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0150 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0150 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0150Mark03]; decide +kernel

theorem checkedPart2Row0150Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0150 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0150 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0150Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0150 : indexedFinalGate seedPart2Row0150 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0150) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0150Mark00, checkedPart2Row0150Mark01, checkedPart2Row0150Mark02, checkedPart2Row0150Mark03, checkedPart2Row0150Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0150

theorem checkedPart2Row0151Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0151 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0151 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0151Mark00]; decide +kernel

theorem checkedPart2Row0151Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0151 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0151 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0151Mark01]; decide +kernel

theorem checkedPart2Row0151Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0151 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0151 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0151Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0151 : indexedFinalGate seedPart2Row0151 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0151) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0151Mark00, checkedPart2Row0151Mark01, checkedPart2Row0151Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0151

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
