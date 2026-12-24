module

public import FiniteTopologyThirteenSingle327Residual1604To1611Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1604Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1604 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1604 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1604Mark00]
  decide +kernel

theorem checkedPart2Row1604Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1604 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1604 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1604Mark01]
  decide +kernel

theorem checkedPart2Row1604Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1604 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1604 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1604Mark02]
  decide +kernel

theorem checkedPart2Row1604Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1604 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1604 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1604Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1604 : indexedFinalGate seedPart2Row1604 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1604) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1604Mark00, checkedPart2Row1604Mark01, checkedPart2Row1604Mark02, checkedPart2Row1604Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1604

theorem checkedPart2Row1605Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1605 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1605 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1605Mark00]
  decide +kernel

theorem checkedPart2Row1605Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1605 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1605 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1605Mark01]
  decide +kernel

theorem checkedPart2Row1605Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1605 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1605 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1605Mark02]
  decide +kernel

theorem checkedPart2Row1605Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1605 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1605 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1605Mark03]
  decide +kernel

theorem checkedPart2Row1605Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1605 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1605 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1605Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1605 : indexedFinalGate seedPart2Row1605 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1605) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1605Mark00, checkedPart2Row1605Mark01, checkedPart2Row1605Mark02, checkedPart2Row1605Mark03, checkedPart2Row1605Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1605

theorem checkedPart2Row1606Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1606 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1606 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1606Mark00]
  decide +kernel

theorem checkedPart2Row1606Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1606 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1606 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1606Mark01]
  decide +kernel

theorem checkedPart2Row1606Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1606 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1606 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1606Mark02]
  decide +kernel

theorem checkedPart2Row1606Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1606 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1606 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1606Mark03]
  decide +kernel

theorem checkedPart2Row1606Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1606 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1606 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1606Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1606 : indexedFinalGate seedPart2Row1606 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1606) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1606Mark00, checkedPart2Row1606Mark01, checkedPart2Row1606Mark02, checkedPart2Row1606Mark03, checkedPart2Row1606Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1606

theorem checkedPart2Row1607Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1607 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1607 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1607Mark00]
  decide +kernel

theorem checkedPart2Row1607Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1607 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1607 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1607Mark01]
  decide +kernel

theorem checkedPart2Row1607Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1607 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1607 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1607Mark02]
  decide +kernel

theorem checkedPart2Row1607Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1607 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1607 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1607Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1607 : indexedFinalGate seedPart2Row1607 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1607) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1607Mark00, checkedPart2Row1607Mark01, checkedPart2Row1607Mark02, checkedPart2Row1607Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1607

theorem checkedPart2Row1608Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1608 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1608 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1608Mark00]
  decide +kernel

theorem checkedPart2Row1608Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1608 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1608 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1608Mark01]
  decide +kernel

theorem checkedPart2Row1608Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1608 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1608 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1608Mark02]
  decide +kernel

theorem checkedPart2Row1608Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1608 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1608 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1608Mark03]
  decide +kernel

theorem checkedPart2Row1608Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1608 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1608 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1608Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1608 : indexedFinalGate seedPart2Row1608 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1608) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1608Mark00, checkedPart2Row1608Mark01, checkedPart2Row1608Mark02, checkedPart2Row1608Mark03, checkedPart2Row1608Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1608

theorem checkedPart2Row1609Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1609 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1609 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1609Mark00]
  decide +kernel

theorem checkedPart2Row1609Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1609 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1609 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1609Mark01]
  decide +kernel

theorem checkedPart2Row1609Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1609 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1609 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1609Mark02]
  decide +kernel

theorem checkedPart2Row1609Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1609 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1609 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1609Mark03]
  decide +kernel

theorem checkedPart2Row1609Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1609 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1609 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1609Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1609 : indexedFinalGate seedPart2Row1609 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1609) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1609Mark00, checkedPart2Row1609Mark01, checkedPart2Row1609Mark02, checkedPart2Row1609Mark03, checkedPart2Row1609Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1609

theorem checkedPart2Row1610Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1610 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1610 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1610Mark00]
  decide +kernel

theorem checkedPart2Row1610Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1610 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1610 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1610Mark01]
  decide +kernel

theorem checkedPart2Row1610Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1610 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1610 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1610Mark02]
  decide +kernel

theorem checkedPart2Row1610Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1610 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1610 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1610Mark03]
  decide +kernel

theorem checkedPart2Row1610Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1610 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1610 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1610Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1610 : indexedFinalGate seedPart2Row1610 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1610) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1610Mark00, checkedPart2Row1610Mark01, checkedPart2Row1610Mark02, checkedPart2Row1610Mark03, checkedPart2Row1610Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1610

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
