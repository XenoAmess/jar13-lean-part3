module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0144To0152
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0144Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0144 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0144 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0144Mark01]; decide +kernel

theorem checkedPart1Row0144Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0144 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0144 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0144Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0144 : indexedFinalGate seedPart1Row0144 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0144) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0144Mark01, checkedPart1Row0144Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0144

theorem checkedPart1Row0145Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0145 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0145 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0145Mark00]; decide +kernel

theorem checkedPart1Row0145Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0145 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0145 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0145Mark01]; decide +kernel

theorem checkedPart1Row0145Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0145 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0145 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0145Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0145 : indexedFinalGate seedPart1Row0145 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0145) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0145Mark00, checkedPart1Row0145Mark01, checkedPart1Row0145Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0145

theorem checkedPart1Row0146Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0146 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0146 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0146Mark00]; decide +kernel

theorem checkedPart1Row0146Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0146 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0146 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0146Mark01]; decide +kernel

theorem checkedPart1Row0146Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0146 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0146 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0146Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0146 : indexedFinalGate seedPart1Row0146 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0146) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0146Mark00, checkedPart1Row0146Mark01, checkedPart1Row0146Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0146

theorem checkedPart1Row0147Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0147 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0147 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0147Mark00]; decide +kernel

theorem checkedPart1Row0147Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0147 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0147 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0147Mark01]; decide +kernel

theorem checkedPart1Row0147Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0147 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0147 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0147Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0147 : indexedFinalGate seedPart1Row0147 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0147) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0147Mark00, checkedPart1Row0147Mark01, checkedPart1Row0147Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0147

theorem checkedPart1Row0148Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0148 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0148 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0148Mark00]; decide +kernel

theorem checkedPart1Row0148Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0148 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0148 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0148Mark01]; decide +kernel

theorem checkedPart1Row0148Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0148 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0148 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0148Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0148 : indexedFinalGate seedPart1Row0148 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0148) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0148Mark00, checkedPart1Row0148Mark01, checkedPart1Row0148Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0148

theorem checkedPart1Row0149Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0149 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0149 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0149Mark00]; decide +kernel

theorem checkedPart1Row0149Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0149 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0149 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0149Mark01]; decide +kernel

theorem checkedPart1Row0149Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0149 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0149 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0149Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0149 : indexedFinalGate seedPart1Row0149 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0149) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0149Mark00, checkedPart1Row0149Mark01, checkedPart1Row0149Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0149

theorem checkedPart1Row0150Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0150 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0150 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0150Mark00]; decide +kernel

theorem checkedPart1Row0150Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0150 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0150 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0150Mark01]; decide +kernel

theorem checkedPart1Row0150Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0150 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0150 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0150Mark02]; decide +kernel

theorem checkedPart1Row0150Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0150 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0150 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0150Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0150 : indexedFinalGate seedPart1Row0150 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0150) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0150Mark00, checkedPart1Row0150Mark01, checkedPart1Row0150Mark02, checkedPart1Row0150Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0150

theorem checkedPart1Row0151Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0151 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0151 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0151Mark00]; decide +kernel

theorem checkedPart1Row0151Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0151 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0151 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0151Mark01]; decide +kernel

theorem checkedPart1Row0151Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0151 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0151 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0151Mark02]; decide +kernel

theorem checkedPart1Row0151Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0151 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0151 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0151Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0151 : indexedFinalGate seedPart1Row0151 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0151) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0151Mark00, checkedPart1Row0151Mark01, checkedPart1Row0151Mark02, checkedPart1Row0151Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0151

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
