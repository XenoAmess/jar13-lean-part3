module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0176To0184
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0176Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0176 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0176 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0176Mark00]; decide +kernel

theorem checkedPart1Row0176Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0176 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0176 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0176Mark01]; decide +kernel

theorem checkedPart1Row0176Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0176 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0176 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0176Mark02]; decide +kernel

theorem checkedPart1Row0176Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0176 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0176 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0176Mark03]; decide +kernel

theorem checkedPart1Row0176Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0176 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0176 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0176Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0176 : indexedFinalGate seedPart1Row0176 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0176) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0176Mark00, checkedPart1Row0176Mark01, checkedPart1Row0176Mark02, checkedPart1Row0176Mark03, checkedPart1Row0176Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0176

theorem checkedPart1Row0177Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0177 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0177 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0177Mark00]; decide +kernel

theorem checkedPart1Row0177Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0177 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0177 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0177Mark01]; decide +kernel

theorem checkedPart1Row0177Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0177 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0177 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0177Mark02]; decide +kernel

theorem checkedPart1Row0177Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0177 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0177 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0177Mark03]; decide +kernel

theorem checkedPart1Row0177Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0177 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0177 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0177Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0177 : indexedFinalGate seedPart1Row0177 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0177) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0177Mark00, checkedPart1Row0177Mark01, checkedPart1Row0177Mark02, checkedPart1Row0177Mark03, checkedPart1Row0177Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0177

theorem checkedPart1Row0178Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0178 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0178 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0178Mark00]; decide +kernel

theorem checkedPart1Row0178Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0178 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0178 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0178Mark01]; decide +kernel

theorem checkedPart1Row0178Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0178 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0178 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0178Mark02]; decide +kernel

theorem checkedPart1Row0178Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0178 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0178 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0178Mark03]; decide +kernel

theorem checkedPart1Row0178Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0178 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0178 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0178Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0178 : indexedFinalGate seedPart1Row0178 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0178) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0178Mark00, checkedPart1Row0178Mark01, checkedPart1Row0178Mark02, checkedPart1Row0178Mark03, checkedPart1Row0178Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0178

theorem checkedPart1Row0179Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0179 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0179 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0179Mark00]; decide +kernel

theorem checkedPart1Row0179Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0179 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0179 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0179Mark01]; decide +kernel

theorem checkedPart1Row0179Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0179 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0179 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0179Mark02]; decide +kernel

theorem checkedPart1Row0179Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0179 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0179 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0179Mark03]; decide +kernel

theorem checkedPart1Row0179Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0179 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0179 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0179Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0179 : indexedFinalGate seedPart1Row0179 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0179) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0179Mark00, checkedPart1Row0179Mark01, checkedPart1Row0179Mark02, checkedPart1Row0179Mark03, checkedPart1Row0179Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0179

theorem checkedPart1Row0180Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0180 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0180 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0180Mark00]; decide +kernel

theorem checkedPart1Row0180Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0180 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0180 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0180Mark01]; decide +kernel

theorem checkedPart1Row0180Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0180 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0180 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0180Mark02]; decide +kernel

theorem checkedPart1Row0180Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0180 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0180 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0180Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0180 : indexedFinalGate seedPart1Row0180 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0180) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0180Mark00, checkedPart1Row0180Mark01, checkedPart1Row0180Mark02, checkedPart1Row0180Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0180

theorem checkedPart1Row0181Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0181 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0181 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0181Mark00]; decide +kernel

theorem checkedPart1Row0181Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0181 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0181 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0181Mark01]; decide +kernel

theorem checkedPart1Row0181Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0181 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0181 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0181Mark02]; decide +kernel

theorem checkedPart1Row0181Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0181 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0181 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0181Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0181 : indexedFinalGate seedPart1Row0181 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0181) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0181Mark00, checkedPart1Row0181Mark01, checkedPart1Row0181Mark02, checkedPart1Row0181Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0181

theorem checkedPart1Row0182Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0182 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0182 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0182Mark00]; decide +kernel

theorem checkedPart1Row0182Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0182 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0182 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0182Mark01]; decide +kernel

theorem checkedPart1Row0182Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0182 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0182 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0182Mark02]; decide +kernel

theorem checkedPart1Row0182Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0182 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0182 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0182Mark03]; decide +kernel

theorem checkedPart1Row0182Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0182 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0182 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0182Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0182 : indexedFinalGate seedPart1Row0182 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0182) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0182Mark00, checkedPart1Row0182Mark01, checkedPart1Row0182Mark02, checkedPart1Row0182Mark03, checkedPart1Row0182Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0182

theorem checkedPart1Row0183Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0183 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0183 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0183Mark00]; decide +kernel

theorem checkedPart1Row0183Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0183 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0183 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0183Mark01]; decide +kernel

theorem checkedPart1Row0183Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0183 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0183 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0183Mark02]; decide +kernel

theorem checkedPart1Row0183Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0183 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0183 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0183Mark03]; decide +kernel

theorem checkedPart1Row0183Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0183 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0183 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0183Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0183 : indexedFinalGate seedPart1Row0183 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0183) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0183Mark00, checkedPart1Row0183Mark01, checkedPart1Row0183Mark02, checkedPart1Row0183Mark03, checkedPart1Row0183Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0183

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
