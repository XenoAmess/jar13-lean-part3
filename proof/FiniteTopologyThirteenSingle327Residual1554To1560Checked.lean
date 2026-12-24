module

public import FiniteTopologyThirteenSingle327Residual1554To1560Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1554Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1554 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1554 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1554Mark01]
  decide +kernel

theorem checkedPart2Row1554Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1554 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1554 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1554Mark02]
  decide +kernel

theorem checkedPart2Row1554Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1554 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1554 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1554Mark03]
  decide +kernel

theorem checkedPart2Row1554Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1554 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1554 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1554Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1554 : indexedFinalGate seedPart2Row1554 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1554) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1554Mark01, checkedPart2Row1554Mark02, checkedPart2Row1554Mark03, checkedPart2Row1554Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1554

theorem checkedPart2Row1555Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1555 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1555 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1555Mark00]
  decide +kernel

theorem checkedPart2Row1555Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1555 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1555 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1555Mark01]
  decide +kernel

theorem checkedPart2Row1555Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1555 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1555 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1555Mark02]
  decide +kernel

theorem checkedPart2Row1555Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1555 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1555 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1555Mark03]
  decide +kernel

theorem checkedPart2Row1555Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1555 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1555 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1555Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1555 : indexedFinalGate seedPart2Row1555 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1555) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1555Mark00, checkedPart2Row1555Mark01, checkedPart2Row1555Mark02, checkedPart2Row1555Mark03, checkedPart2Row1555Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1555

theorem checkedPart2Row1556Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1556 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1556 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1556Mark00]
  decide +kernel

theorem checkedPart2Row1556Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1556 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1556 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1556Mark01]
  decide +kernel

theorem checkedPart2Row1556Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1556 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1556 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1556Mark02]
  decide +kernel

theorem checkedPart2Row1556Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1556 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1556 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1556Mark03]
  decide +kernel

theorem checkedPart2Row1556Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1556 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1556 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1556Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1556 : indexedFinalGate seedPart2Row1556 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1556) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1556Mark00, checkedPart2Row1556Mark01, checkedPart2Row1556Mark02, checkedPart2Row1556Mark03, checkedPart2Row1556Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1556

theorem checkedPart2Row1557Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1557 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1557 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1557Mark00]
  decide +kernel

theorem checkedPart2Row1557Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1557 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1557 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1557Mark01]
  decide +kernel

theorem checkedPart2Row1557Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1557 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1557 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1557Mark02]
  decide +kernel

theorem checkedPart2Row1557Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1557 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1557 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1557Mark03]
  decide +kernel

theorem checkedPart2Row1557Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1557 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1557 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1557Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1557 : indexedFinalGate seedPart2Row1557 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1557) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1557Mark00, checkedPart2Row1557Mark01, checkedPart2Row1557Mark02, checkedPart2Row1557Mark03, checkedPart2Row1557Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1557

theorem checkedPart2Row1558Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1558 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1558 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1558Mark00]
  decide +kernel

theorem checkedPart2Row1558Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1558 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1558 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1558Mark01]
  decide +kernel

theorem checkedPart2Row1558Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1558 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1558 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1558Mark02]
  decide +kernel

theorem checkedPart2Row1558Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1558 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1558 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1558Mark03]
  decide +kernel

theorem checkedPart2Row1558Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1558 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1558 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1558Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1558 : indexedFinalGate seedPart2Row1558 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1558) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1558Mark00, checkedPart2Row1558Mark01, checkedPart2Row1558Mark02, checkedPart2Row1558Mark03, checkedPart2Row1558Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1558

theorem checkedPart2Row1559Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1559 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1559 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1559Mark00]
  decide +kernel

theorem checkedPart2Row1559Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1559 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1559 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1559Mark01]
  decide +kernel

theorem checkedPart2Row1559Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1559 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1559 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1559Mark02]
  decide +kernel

theorem checkedPart2Row1559Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1559 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1559 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1559Mark03]
  decide +kernel

theorem checkedPart2Row1559Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1559 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1559 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1559Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1559 : indexedFinalGate seedPart2Row1559 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1559) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1559Mark00, checkedPart2Row1559Mark01, checkedPart2Row1559Mark02, checkedPart2Row1559Mark03, checkedPart2Row1559Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1559

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
