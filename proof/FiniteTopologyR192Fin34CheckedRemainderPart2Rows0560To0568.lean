module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0560To0568
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0560Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0560 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0560 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0560Mark00]; decide +kernel

theorem checkedPart2Row0560Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0560 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0560 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0560Mark01]; decide +kernel

theorem checkedPart2Row0560Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0560 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0560 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0560Mark02]; decide +kernel

theorem checkedPart2Row0560Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0560 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0560 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0560Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0560 : indexedFinalGate seedPart2Row0560 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0560) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0560Mark00, checkedPart2Row0560Mark01, checkedPart2Row0560Mark02, checkedPart2Row0560Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0560

theorem checkedPart2Row0561Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0561 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0561 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0561Mark00]; decide +kernel

theorem checkedPart2Row0561Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0561 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0561 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0561Mark01]; decide +kernel

theorem checkedPart2Row0561Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0561 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0561 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0561Mark02]; decide +kernel

theorem checkedPart2Row0561Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0561 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0561 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0561Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0561 : indexedFinalGate seedPart2Row0561 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0561) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0561Mark00, checkedPart2Row0561Mark01, checkedPart2Row0561Mark02, checkedPart2Row0561Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0561

theorem checkedPart2Row0562Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0562 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0562 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0562Mark00]; decide +kernel

theorem checkedPart2Row0562Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0562 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0562 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0562Mark01]; decide +kernel

theorem checkedPart2Row0562Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0562 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0562 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0562Mark02]; decide +kernel

theorem checkedPart2Row0562Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0562 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0562 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0562Mark03]; decide +kernel

theorem checkedPart2Row0562Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0562 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0562 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0562Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0562 : indexedFinalGate seedPart2Row0562 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0562) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0562Mark00, checkedPart2Row0562Mark01, checkedPart2Row0562Mark02, checkedPart2Row0562Mark03, checkedPart2Row0562Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0562

theorem checkedPart2Row0563Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0563 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0563 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0563Mark00]; decide +kernel

theorem checkedPart2Row0563Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0563 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0563 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0563Mark01]; decide +kernel

theorem checkedPart2Row0563Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0563 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0563 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0563Mark02]; decide +kernel

theorem checkedPart2Row0563Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0563 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0563 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0563Mark03]; decide +kernel

theorem checkedPart2Row0563Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0563 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0563 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0563Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0563 : indexedFinalGate seedPart2Row0563 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0563) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0563Mark00, checkedPart2Row0563Mark01, checkedPart2Row0563Mark02, checkedPart2Row0563Mark03, checkedPart2Row0563Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0563

theorem checkedPart2Row0564Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0564 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0564 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0564Mark00]; decide +kernel

theorem checkedPart2Row0564Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0564 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0564 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0564Mark01]; decide +kernel

theorem checkedPart2Row0564Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0564 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0564 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0564Mark02]; decide +kernel

theorem checkedPart2Row0564Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0564 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0564 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0564Mark03]; decide +kernel

theorem checkedPart2Row0564Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0564 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0564 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0564Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0564 : indexedFinalGate seedPart2Row0564 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0564) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0564Mark00, checkedPart2Row0564Mark01, checkedPart2Row0564Mark02, checkedPart2Row0564Mark03, checkedPart2Row0564Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0564

theorem checkedPart2Row0565Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0565 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0565 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0565Mark00]; decide +kernel

theorem checkedPart2Row0565Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0565 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0565 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0565Mark01]; decide +kernel

theorem checkedPart2Row0565Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0565 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0565 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0565Mark02]; decide +kernel

theorem checkedPart2Row0565Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0565 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0565 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0565Mark03]; decide +kernel

theorem checkedPart2Row0565Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0565 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0565 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0565Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0565 : indexedFinalGate seedPart2Row0565 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0565) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0565Mark00, checkedPart2Row0565Mark01, checkedPart2Row0565Mark02, checkedPart2Row0565Mark03, checkedPart2Row0565Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0565

theorem checkedPart2Row0566Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0566 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0566 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0566Mark00]; decide +kernel

theorem checkedPart2Row0566Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0566 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0566 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0566Mark01]; decide +kernel

theorem checkedPart2Row0566Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0566 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0566 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0566Mark02]; decide +kernel

theorem checkedPart2Row0566Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0566 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0566 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0566Mark03]; decide +kernel

theorem checkedPart2Row0566Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0566 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0566 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0566Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0566 : indexedFinalGate seedPart2Row0566 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0566) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0566Mark00, checkedPart2Row0566Mark01, checkedPart2Row0566Mark02, checkedPart2Row0566Mark03, checkedPart2Row0566Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0566

theorem checkedPart2Row0567Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0567 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0567 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0567Mark00]; decide +kernel

theorem checkedPart2Row0567Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0567 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0567 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0567Mark01]; decide +kernel

theorem checkedPart2Row0567Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0567 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0567 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0567Mark02]; decide +kernel

theorem checkedPart2Row0567Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0567 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0567 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0567Mark03]; decide +kernel

theorem checkedPart2Row0567Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0567 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0567 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0567Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0567 : indexedFinalGate seedPart2Row0567 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0567) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0567Mark00, checkedPart2Row0567Mark01, checkedPart2Row0567Mark02, checkedPart2Row0567Mark03, checkedPart2Row0567Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0567

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
