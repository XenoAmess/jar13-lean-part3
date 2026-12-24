module

public import FiniteTopologyThirteenSingle327Residual1560To1568Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1560Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1560 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1560 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1560Mark00]
  decide +kernel

theorem checkedPart2Row1560Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1560 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1560 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1560Mark01]
  decide +kernel

theorem checkedPart2Row1560Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1560 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1560 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1560Mark02]
  decide +kernel

theorem checkedPart2Row1560Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1560 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1560 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1560Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1560 : indexedFinalGate seedPart2Row1560 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1560) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1560Mark00, checkedPart2Row1560Mark01, checkedPart2Row1560Mark02, checkedPart2Row1560Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1560

theorem checkedPart2Row1561Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1561 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1561 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1561Mark00]
  decide +kernel

theorem checkedPart2Row1561Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1561 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1561 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1561Mark01]
  decide +kernel

theorem checkedPart2Row1561Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1561 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1561 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1561Mark02]
  decide +kernel

theorem checkedPart2Row1561Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1561 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1561 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1561Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1561 : indexedFinalGate seedPart2Row1561 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1561) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1561Mark00, checkedPart2Row1561Mark01, checkedPart2Row1561Mark02, checkedPart2Row1561Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1561

theorem checkedPart2Row1562Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1562 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1562 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1562Mark00]
  decide +kernel

theorem checkedPart2Row1562Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1562 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1562 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1562Mark01]
  decide +kernel

theorem checkedPart2Row1562Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1562 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1562 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1562Mark02]
  decide +kernel

theorem checkedPart2Row1562Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1562 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1562 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1562Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1562 : indexedFinalGate seedPart2Row1562 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1562) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1562Mark00, checkedPart2Row1562Mark01, checkedPart2Row1562Mark02, checkedPart2Row1562Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1562

theorem checkedPart2Row1563Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1563 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1563 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1563Mark00]
  decide +kernel

theorem checkedPart2Row1563Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1563 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1563 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1563Mark01]
  decide +kernel

theorem checkedPart2Row1563Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1563 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1563 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1563Mark02]
  decide +kernel

theorem checkedPart2Row1563Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1563 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1563 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1563Mark03]
  decide +kernel

theorem checkedPart2Row1563Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1563 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1563 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1563Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1563 : indexedFinalGate seedPart2Row1563 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1563) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1563Mark00, checkedPart2Row1563Mark01, checkedPart2Row1563Mark02, checkedPart2Row1563Mark03, checkedPart2Row1563Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1563

theorem checkedPart2Row1564Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1564 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1564 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1564Mark00]
  decide +kernel

theorem checkedPart2Row1564Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1564 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1564 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1564Mark01]
  decide +kernel

theorem checkedPart2Row1564Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1564 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1564 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1564Mark02]
  decide +kernel

theorem checkedPart2Row1564Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1564 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1564 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1564Mark03]
  decide +kernel

theorem checkedPart2Row1564Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1564 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1564 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1564Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1564 : indexedFinalGate seedPart2Row1564 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1564) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1564Mark00, checkedPart2Row1564Mark01, checkedPart2Row1564Mark02, checkedPart2Row1564Mark03, checkedPart2Row1564Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1564

theorem checkedPart2Row1565Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1565 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1565 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1565Mark00]
  decide +kernel

theorem checkedPart2Row1565Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1565 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1565 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1565Mark01]
  decide +kernel

theorem checkedPart2Row1565Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1565 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1565 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1565Mark02]
  decide +kernel

theorem checkedPart2Row1565Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1565 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1565 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1565Mark03]
  decide +kernel

theorem checkedPart2Row1565Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1565 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1565 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1565Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1565 : indexedFinalGate seedPart2Row1565 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1565) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1565Mark00, checkedPart2Row1565Mark01, checkedPart2Row1565Mark02, checkedPart2Row1565Mark03, checkedPart2Row1565Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1565

theorem checkedPart2Row1566Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1566 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1566 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1566Mark00]
  decide +kernel

theorem checkedPart2Row1566Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1566 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1566 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1566Mark01]
  decide +kernel

theorem checkedPart2Row1566Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1566 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1566 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1566Mark02]
  decide +kernel

theorem checkedPart2Row1566Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1566 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1566 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1566Mark03]
  decide +kernel

theorem checkedPart2Row1566Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1566 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1566 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1566Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1566 : indexedFinalGate seedPart2Row1566 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1566) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1566Mark00, checkedPart2Row1566Mark01, checkedPart2Row1566Mark02, checkedPart2Row1566Mark03, checkedPart2Row1566Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1566

theorem checkedPart2Row1567Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1567 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1567 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1567Mark00]
  decide +kernel

theorem checkedPart2Row1567Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1567 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1567 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1567Mark01]
  decide +kernel

theorem checkedPart2Row1567Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1567 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1567 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1567Mark02]
  decide +kernel

theorem checkedPart2Row1567Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1567 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1567 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1567Mark03]
  decide +kernel

theorem checkedPart2Row1567Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1567 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1567 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1567Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1567 : indexedFinalGate seedPart2Row1567 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1567) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1567Mark00, checkedPart2Row1567Mark01, checkedPart2Row1567Mark02, checkedPart2Row1567Mark03, checkedPart2Row1567Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1567

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
