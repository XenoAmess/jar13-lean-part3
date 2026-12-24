module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0712To0720
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0712Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0712 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0712 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0712Mark00]; decide +kernel

theorem checkedPart2Row0712Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0712 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0712 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0712Mark01]; decide +kernel

theorem checkedPart2Row0712Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0712 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0712 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0712Mark02]; decide +kernel

theorem checkedPart2Row0712Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0712 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0712 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0712Mark03]; decide +kernel

theorem checkedPart2Row0712Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0712 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0712 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0712Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0712 : indexedFinalGate seedPart2Row0712 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0712) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0712Mark00, checkedPart2Row0712Mark01, checkedPart2Row0712Mark02, checkedPart2Row0712Mark03, checkedPart2Row0712Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0712

theorem checkedPart2Row0713Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0713 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0713 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0713Mark00]; decide +kernel

theorem checkedPart2Row0713Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0713 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0713 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0713Mark01]; decide +kernel

theorem checkedPart2Row0713Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0713 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0713 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0713Mark02]; decide +kernel

theorem checkedPart2Row0713Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0713 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0713 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0713Mark03]; decide +kernel

theorem checkedPart2Row0713Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0713 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0713 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0713Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0713 : indexedFinalGate seedPart2Row0713 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0713) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0713Mark00, checkedPart2Row0713Mark01, checkedPart2Row0713Mark02, checkedPart2Row0713Mark03, checkedPart2Row0713Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0713

theorem checkedPart2Row0714Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0714 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0714 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0714Mark01]; decide +kernel

theorem checkedPart2Row0714Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0714 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0714 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0714Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0714 : indexedFinalGate seedPart2Row0714 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0714) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0714Mark01, checkedPart2Row0714Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0714

theorem checkedPart2Row0715Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0715 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0715 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0715Mark00]; decide +kernel

theorem checkedPart2Row0715Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0715 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0715 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0715Mark01]; decide +kernel

theorem checkedPart2Row0715Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0715 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0715 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0715Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0715 : indexedFinalGate seedPart2Row0715 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0715) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0715Mark00, checkedPart2Row0715Mark01, checkedPart2Row0715Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0715

theorem checkedPart2Row0716Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0716 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0716 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0716Mark01]; decide +kernel

theorem checkedPart2Row0716Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0716 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0716 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0716Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0716 : indexedFinalGate seedPart2Row0716 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0716) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0716Mark01, checkedPart2Row0716Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0716

theorem checkedPart2Row0717Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0717 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0717 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0717Mark00]; decide +kernel

theorem checkedPart2Row0717Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0717 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0717 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0717Mark01]; decide +kernel

theorem checkedPart2Row0717Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0717 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0717 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0717Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0717 : indexedFinalGate seedPart2Row0717 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0717) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0717Mark00, checkedPart2Row0717Mark01, checkedPart2Row0717Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0717

theorem checkedPart2Row0718Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0718 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0718 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0718Mark00]; decide +kernel

theorem checkedPart2Row0718Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0718 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0718 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0718Mark01]; decide +kernel

theorem checkedPart2Row0718Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0718 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0718 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0718Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0718 : indexedFinalGate seedPart2Row0718 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0718) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0718Mark00, checkedPart2Row0718Mark01, checkedPart2Row0718Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0718

theorem checkedPart2Row0719Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0719 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0719 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0719Mark00]; decide +kernel

theorem checkedPart2Row0719Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0719 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0719 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0719Mark01]; decide +kernel

theorem checkedPart2Row0719Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0719 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0719 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0719Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0719 : indexedFinalGate seedPart2Row0719 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0719) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0719Mark00, checkedPart2Row0719Mark01, checkedPart2Row0719Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0719

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
