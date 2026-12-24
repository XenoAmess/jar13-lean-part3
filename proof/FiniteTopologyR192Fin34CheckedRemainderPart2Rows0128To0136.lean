module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0128To0136
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0128Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0128 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0128 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0128Mark00]; decide +kernel

theorem checkedPart2Row0128Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0128 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0128 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0128Mark01]; decide +kernel

theorem checkedPart2Row0128Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0128 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0128 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0128Mark02]; decide +kernel

theorem checkedPart2Row0128Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0128 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0128 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0128Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0128 : indexedFinalGate seedPart2Row0128 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0128) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0128Mark00, checkedPart2Row0128Mark01, checkedPart2Row0128Mark02, checkedPart2Row0128Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0128

theorem checkedPart2Row0129Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0129 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0129 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0129Mark00]; decide +kernel

theorem checkedPart2Row0129Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0129 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0129 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0129Mark01]; decide +kernel

theorem checkedPart2Row0129Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0129 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0129 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0129Mark02]; decide +kernel

theorem checkedPart2Row0129Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0129 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0129 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0129Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0129 : indexedFinalGate seedPart2Row0129 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0129) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0129Mark00, checkedPart2Row0129Mark01, checkedPart2Row0129Mark02, checkedPart2Row0129Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0129

theorem checkedPart2Row0130Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0130 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0130 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0130Mark00]; decide +kernel

theorem checkedPart2Row0130Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0130 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0130 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0130Mark01]; decide +kernel

theorem checkedPart2Row0130Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0130 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0130 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0130Mark02]; decide +kernel

theorem checkedPart2Row0130Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0130 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0130 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0130Mark03]; decide +kernel

theorem checkedPart2Row0130Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0130 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0130 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0130Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0130 : indexedFinalGate seedPart2Row0130 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0130) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0130Mark00, checkedPart2Row0130Mark01, checkedPart2Row0130Mark02, checkedPart2Row0130Mark03, checkedPart2Row0130Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0130

theorem checkedPart2Row0131Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0131 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0131 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0131Mark00]; decide +kernel

theorem checkedPart2Row0131Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0131 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0131 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0131Mark01]; decide +kernel

theorem checkedPart2Row0131Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0131 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0131 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0131Mark02]; decide +kernel

theorem checkedPart2Row0131Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0131 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0131 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0131Mark03]; decide +kernel

theorem checkedPart2Row0131Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0131 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0131 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0131Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0131 : indexedFinalGate seedPart2Row0131 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0131) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0131Mark00, checkedPart2Row0131Mark01, checkedPart2Row0131Mark02, checkedPart2Row0131Mark03, checkedPart2Row0131Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0131

theorem checkedPart2Row0132Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0132 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0132 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0132Mark00]; decide +kernel

theorem checkedPart2Row0132Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0132 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0132 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0132Mark01]; decide +kernel

theorem checkedPart2Row0132Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0132 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0132 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0132Mark02]; decide +kernel

theorem checkedPart2Row0132Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0132 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0132 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0132Mark03]; decide +kernel

theorem checkedPart2Row0132Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0132 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0132 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0132Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0132 : indexedFinalGate seedPart2Row0132 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0132) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0132Mark00, checkedPart2Row0132Mark01, checkedPart2Row0132Mark02, checkedPart2Row0132Mark03, checkedPart2Row0132Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0132

theorem checkedPart2Row0133Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0133 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0133 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0133Mark00]; decide +kernel

theorem checkedPart2Row0133Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0133 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0133 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0133Mark01]; decide +kernel

theorem checkedPart2Row0133Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0133 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0133 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0133Mark02]; decide +kernel

theorem checkedPart2Row0133Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0133 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0133 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0133Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0133 : indexedFinalGate seedPart2Row0133 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0133) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0133Mark00, checkedPart2Row0133Mark01, checkedPart2Row0133Mark02, checkedPart2Row0133Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0133

theorem checkedPart2Row0134Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0134 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0134 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0134Mark00]; decide +kernel

theorem checkedPart2Row0134Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0134 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0134 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0134Mark01]; decide +kernel

theorem checkedPart2Row0134Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0134 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0134 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0134Mark02]; decide +kernel

theorem checkedPart2Row0134Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0134 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0134 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0134Mark03]; decide +kernel

theorem checkedPart2Row0134Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0134 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0134 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0134Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0134 : indexedFinalGate seedPart2Row0134 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0134) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0134Mark00, checkedPart2Row0134Mark01, checkedPart2Row0134Mark02, checkedPart2Row0134Mark03, checkedPart2Row0134Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0134

theorem checkedPart2Row0135Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0135 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0135 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0135Mark00]; decide +kernel

theorem checkedPart2Row0135Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0135 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0135 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0135Mark01]; decide +kernel

theorem checkedPart2Row0135Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0135 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0135 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0135Mark02]; decide +kernel

theorem checkedPart2Row0135Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0135 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0135 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0135Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0135 : indexedFinalGate seedPart2Row0135 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0135) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0135Mark00, checkedPart2Row0135Mark01, checkedPart2Row0135Mark02, checkedPart2Row0135Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0135

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
