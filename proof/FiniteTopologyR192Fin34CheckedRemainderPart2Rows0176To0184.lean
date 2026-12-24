module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0176To0184
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0176Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0176 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0176 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0176Mark00]; decide +kernel

theorem checkedPart2Row0176Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0176 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0176 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0176Mark01]; decide +kernel

theorem checkedPart2Row0176Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0176 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0176 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0176Mark02]; decide +kernel

theorem checkedPart2Row0176Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0176 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0176 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0176Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0176 : indexedFinalGate seedPart2Row0176 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0176) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0176Mark00, checkedPart2Row0176Mark01, checkedPart2Row0176Mark02, checkedPart2Row0176Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0176

theorem checkedPart2Row0177Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0177 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0177 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0177Mark00]; decide +kernel

theorem checkedPart2Row0177Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0177 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0177 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0177Mark01]; decide +kernel

theorem checkedPart2Row0177Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0177 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0177 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0177Mark02]; decide +kernel

theorem checkedPart2Row0177Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0177 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0177 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0177Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0177 : indexedFinalGate seedPart2Row0177 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0177) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0177Mark00, checkedPart2Row0177Mark01, checkedPart2Row0177Mark02, checkedPart2Row0177Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0177

theorem checkedPart2Row0178Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0178 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0178 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0178Mark00]; decide +kernel

theorem checkedPart2Row0178Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0178 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0178 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0178Mark01]; decide +kernel

theorem checkedPart2Row0178Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0178 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0178 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0178Mark02]; decide +kernel

theorem checkedPart2Row0178Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0178 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0178 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0178Mark03]; decide +kernel

theorem checkedPart2Row0178Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0178 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0178 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0178Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0178 : indexedFinalGate seedPart2Row0178 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0178) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0178Mark00, checkedPart2Row0178Mark01, checkedPart2Row0178Mark02, checkedPart2Row0178Mark03, checkedPart2Row0178Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0178

theorem checkedPart2Row0179Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0179 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0179 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0179Mark00]; decide +kernel

theorem checkedPart2Row0179Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0179 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0179 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0179Mark01]; decide +kernel

theorem checkedPart2Row0179Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0179 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0179 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0179Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0179 : indexedFinalGate seedPart2Row0179 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0179) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0179Mark00, checkedPart2Row0179Mark01, checkedPart2Row0179Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0179

theorem checkedPart2Row0180Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0180 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0180 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0180Mark00]; decide +kernel

theorem checkedPart2Row0180Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0180 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0180 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0180Mark01]; decide +kernel

theorem checkedPart2Row0180Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0180 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0180 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0180Mark02]; decide +kernel

theorem checkedPart2Row0180Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0180 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0180 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0180Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0180 : indexedFinalGate seedPart2Row0180 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0180) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0180Mark00, checkedPart2Row0180Mark01, checkedPart2Row0180Mark02, checkedPart2Row0180Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0180

theorem checkedPart2Row0181Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0181 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0181 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0181Mark00]; decide +kernel

theorem checkedPart2Row0181Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0181 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0181 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0181Mark01]; decide +kernel

theorem checkedPart2Row0181Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0181 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0181 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0181Mark02]; decide +kernel

theorem checkedPart2Row0181Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0181 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0181 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0181Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0181 : indexedFinalGate seedPart2Row0181 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0181) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0181Mark00, checkedPart2Row0181Mark01, checkedPart2Row0181Mark02, checkedPart2Row0181Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0181

theorem checkedPart2Row0182Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0182 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0182 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0182Mark00]; decide +kernel

theorem checkedPart2Row0182Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0182 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0182 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0182Mark01]; decide +kernel

theorem checkedPart2Row0182Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0182 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0182 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0182Mark02]; decide +kernel

theorem checkedPart2Row0182Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0182 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0182 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0182Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0182 : indexedFinalGate seedPart2Row0182 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0182) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0182Mark00, checkedPart2Row0182Mark01, checkedPart2Row0182Mark02, checkedPart2Row0182Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0182

theorem checkedPart2Row0183Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0183 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0183 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0183Mark00]; decide +kernel

theorem checkedPart2Row0183Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0183 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0183 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0183Mark01]; decide +kernel

theorem checkedPart2Row0183Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0183 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0183 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0183Mark02]; decide +kernel

theorem checkedPart2Row0183Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0183 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0183 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0183Mark03]; decide +kernel

theorem checkedPart2Row0183Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0183 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0183 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0183Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0183 : indexedFinalGate seedPart2Row0183 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0183) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0183Mark00, checkedPart2Row0183Mark01, checkedPart2Row0183Mark02, checkedPart2Row0183Mark03, checkedPart2Row0183Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0183

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
