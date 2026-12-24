module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0560To0568
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0560Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0560 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0560 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0560Mark00]; decide +kernel

theorem checkedPart1Row0560Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0560 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0560 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0560Mark01]; decide +kernel

theorem checkedPart1Row0560Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0560 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0560 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0560Mark02]; decide +kernel

theorem checkedPart1Row0560Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0560 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0560 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0560Mark03]; decide +kernel

theorem checkedPart1Row0560Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0560 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0560 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0560Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0560 : indexedFinalGate seedPart1Row0560 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0560) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0560Mark00, checkedPart1Row0560Mark01, checkedPart1Row0560Mark02, checkedPart1Row0560Mark03, checkedPart1Row0560Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0560

theorem checkedPart1Row0561Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0561 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0561 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0561Mark00]; decide +kernel

theorem checkedPart1Row0561Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0561 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0561 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0561Mark01]; decide +kernel

theorem checkedPart1Row0561Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0561 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0561 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0561Mark02]; decide +kernel

theorem checkedPart1Row0561Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0561 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0561 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0561Mark03]; decide +kernel

theorem checkedPart1Row0561Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0561 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0561 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0561Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0561 : indexedFinalGate seedPart1Row0561 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0561) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0561Mark00, checkedPart1Row0561Mark01, checkedPart1Row0561Mark02, checkedPart1Row0561Mark03, checkedPart1Row0561Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0561

theorem checkedPart1Row0562Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0562 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0562 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0562Mark00]; decide +kernel

theorem checkedPart1Row0562Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0562 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0562 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0562Mark01]; decide +kernel

theorem checkedPart1Row0562Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0562 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0562 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0562Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0562 : indexedFinalGate seedPart1Row0562 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0562) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0562Mark00, checkedPart1Row0562Mark01, checkedPart1Row0562Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0562

theorem checkedPart1Row0563Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0563 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0563 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0563Mark00]; decide +kernel

theorem checkedPart1Row0563Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0563 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0563 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0563Mark01]; decide +kernel

theorem checkedPart1Row0563Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0563 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0563 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0563Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0563 : indexedFinalGate seedPart1Row0563 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0563) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0563Mark00, checkedPart1Row0563Mark01, checkedPart1Row0563Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0563

theorem checkedPart1Row0564Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0564 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0564 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0564Mark00]; decide +kernel

theorem checkedPart1Row0564Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0564 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0564 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0564Mark01]; decide +kernel

theorem checkedPart1Row0564Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0564 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0564 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0564Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0564 : indexedFinalGate seedPart1Row0564 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0564) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0564Mark00, checkedPart1Row0564Mark01, checkedPart1Row0564Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0564

theorem checkedPart1Row0565Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0565 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0565 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0565Mark00]; decide +kernel

theorem checkedPart1Row0565Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0565 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0565 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0565Mark01]; decide +kernel

theorem checkedPart1Row0565Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0565 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0565 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0565Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0565 : indexedFinalGate seedPart1Row0565 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0565) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0565Mark00, checkedPart1Row0565Mark01, checkedPart1Row0565Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0565

theorem checkedPart1Row0566Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0566 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0566 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0566Mark00]; decide +kernel

theorem checkedPart1Row0566Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0566 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0566 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0566Mark01]; decide +kernel

theorem checkedPart1Row0566Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0566 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0566 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0566Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0566 : indexedFinalGate seedPart1Row0566 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0566) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0566Mark00, checkedPart1Row0566Mark01, checkedPart1Row0566Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0566

theorem checkedPart1Row0567Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0567 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0567 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0567Mark00]; decide +kernel

theorem checkedPart1Row0567Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0567 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0567 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0567Mark01]; decide +kernel

theorem checkedPart1Row0567Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0567 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0567 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0567Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0567 : indexedFinalGate seedPart1Row0567 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0567) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0567Mark00, checkedPart1Row0567Mark01, checkedPart1Row0567Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0567

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
