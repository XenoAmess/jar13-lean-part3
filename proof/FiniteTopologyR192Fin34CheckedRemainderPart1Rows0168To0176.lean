module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0168To0176
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0168Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0168 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0168 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0168Mark00]; decide +kernel

theorem checkedPart1Row0168Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0168 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0168 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0168Mark01]; decide +kernel

theorem checkedPart1Row0168Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0168 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0168 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0168Mark02]; decide +kernel

theorem checkedPart1Row0168Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0168 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0168 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0168Mark03]; decide +kernel

theorem checkedPart1Row0168Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0168 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0168 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0168Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0168 : indexedFinalGate seedPart1Row0168 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0168) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0168Mark00, checkedPart1Row0168Mark01, checkedPart1Row0168Mark02, checkedPart1Row0168Mark03, checkedPart1Row0168Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0168

theorem checkedPart1Row0169Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0169 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0169 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0169Mark00]; decide +kernel

theorem checkedPart1Row0169Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0169 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0169 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0169Mark01]; decide +kernel

theorem checkedPart1Row0169Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0169 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0169 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0169Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0169 : indexedFinalGate seedPart1Row0169 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0169) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0169Mark00, checkedPart1Row0169Mark01, checkedPart1Row0169Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0169

theorem checkedPart1Row0170Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0170 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0170 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0170Mark00]; decide +kernel

theorem checkedPart1Row0170Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0170 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0170 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0170Mark01]; decide +kernel

theorem checkedPart1Row0170Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0170 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0170 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0170Mark02]; decide +kernel

theorem checkedPart1Row0170Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0170 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0170 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0170Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0170 : indexedFinalGate seedPart1Row0170 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0170) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0170Mark00, checkedPart1Row0170Mark01, checkedPart1Row0170Mark02, checkedPart1Row0170Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0170

theorem checkedPart1Row0171Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0171 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0171 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0171Mark00]; decide +kernel

theorem checkedPart1Row0171Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0171 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0171 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0171Mark01]; decide +kernel

theorem checkedPart1Row0171Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0171 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0171 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0171Mark02]; decide +kernel

theorem checkedPart1Row0171Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0171 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0171 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0171Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0171 : indexedFinalGate seedPart1Row0171 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0171) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0171Mark00, checkedPart1Row0171Mark01, checkedPart1Row0171Mark02, checkedPart1Row0171Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0171

theorem checkedPart1Row0172Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0172 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0172 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0172Mark00]; decide +kernel

theorem checkedPart1Row0172Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0172 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0172 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0172Mark01]; decide +kernel

theorem checkedPart1Row0172Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0172 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0172 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0172Mark02]; decide +kernel

theorem checkedPart1Row0172Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0172 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0172 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0172Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0172 : indexedFinalGate seedPart1Row0172 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0172) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0172Mark00, checkedPart1Row0172Mark01, checkedPart1Row0172Mark02, checkedPart1Row0172Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0172

theorem checkedPart1Row0173Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0173 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0173 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0173Mark00]; decide +kernel

theorem checkedPart1Row0173Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0173 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0173 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0173Mark01]; decide +kernel

theorem checkedPart1Row0173Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0173 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0173 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0173Mark02]; decide +kernel

theorem checkedPart1Row0173Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0173 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0173 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0173Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0173 : indexedFinalGate seedPart1Row0173 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0173) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0173Mark00, checkedPart1Row0173Mark01, checkedPart1Row0173Mark02, checkedPart1Row0173Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0173

theorem checkedPart1Row0174Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0174 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0174 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0174Mark00]; decide +kernel

theorem checkedPart1Row0174Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0174 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0174 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0174Mark01]; decide +kernel

theorem checkedPart1Row0174Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0174 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0174 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0174Mark02]; decide +kernel

theorem checkedPart1Row0174Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0174 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0174 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0174Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0174 : indexedFinalGate seedPart1Row0174 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0174) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0174Mark00, checkedPart1Row0174Mark01, checkedPart1Row0174Mark02, checkedPart1Row0174Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0174

theorem checkedPart1Row0175Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0175 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0175 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0175Mark00]; decide +kernel

theorem checkedPart1Row0175Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0175 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0175 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0175Mark01]; decide +kernel

theorem checkedPart1Row0175Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0175 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0175 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0175Mark02]; decide +kernel

theorem checkedPart1Row0175Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0175 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0175 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0175Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0175 : indexedFinalGate seedPart1Row0175 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0175) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0175Mark00, checkedPart1Row0175Mark01, checkedPart1Row0175Mark02, checkedPart1Row0175Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0175

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
