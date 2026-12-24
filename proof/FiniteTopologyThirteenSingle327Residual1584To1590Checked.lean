module

public import FiniteTopologyThirteenSingle327Residual1584To1590Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1584Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1584 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1584 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1584Mark01]
  decide +kernel

theorem checkedPart2Row1584Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1584 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1584 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1584Mark02]
  decide +kernel

theorem checkedPart2Row1584Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1584 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1584 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1584Mark03]
  decide +kernel

theorem checkedPart2Row1584Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1584 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1584 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1584Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1584 : indexedFinalGate seedPart2Row1584 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1584) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1584Mark01, checkedPart2Row1584Mark02, checkedPart2Row1584Mark03, checkedPart2Row1584Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1584

theorem checkedPart2Row1585Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1585 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1585 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1585Mark00]
  decide +kernel

theorem checkedPart2Row1585Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1585 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1585 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1585Mark01]
  decide +kernel

theorem checkedPart2Row1585Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1585 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1585 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1585Mark02]
  decide +kernel

theorem checkedPart2Row1585Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1585 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1585 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1585Mark03]
  decide +kernel

theorem checkedPart2Row1585Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1585 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1585 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1585Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1585 : indexedFinalGate seedPart2Row1585 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1585) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1585Mark00, checkedPart2Row1585Mark01, checkedPart2Row1585Mark02, checkedPart2Row1585Mark03, checkedPart2Row1585Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1585

theorem checkedPart2Row1586Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1586 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1586 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1586Mark00]
  decide +kernel

theorem checkedPart2Row1586Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1586 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1586 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1586Mark01]
  decide +kernel

theorem checkedPart2Row1586Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1586 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1586 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1586Mark02]
  decide +kernel

theorem checkedPart2Row1586Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1586 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1586 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1586Mark03]
  decide +kernel

theorem checkedPart2Row1586Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1586 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1586 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1586Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1586 : indexedFinalGate seedPart2Row1586 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1586) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1586Mark00, checkedPart2Row1586Mark01, checkedPart2Row1586Mark02, checkedPart2Row1586Mark03, checkedPart2Row1586Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1586

theorem checkedPart2Row1587Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1587 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1587 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1587Mark00]
  decide +kernel

theorem checkedPart2Row1587Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1587 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1587 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1587Mark01]
  decide +kernel

theorem checkedPart2Row1587Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1587 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1587 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1587Mark02]
  decide +kernel

theorem checkedPart2Row1587Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1587 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1587 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1587Mark03]
  decide +kernel

theorem checkedPart2Row1587Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1587 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1587 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1587Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1587 : indexedFinalGate seedPart2Row1587 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1587) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1587Mark00, checkedPart2Row1587Mark01, checkedPart2Row1587Mark02, checkedPart2Row1587Mark03, checkedPart2Row1587Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1587

theorem checkedPart2Row1588Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1588 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1588 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1588Mark00]
  decide +kernel

theorem checkedPart2Row1588Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1588 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1588 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1588Mark01]
  decide +kernel

theorem checkedPart2Row1588Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1588 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1588 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1588Mark02]
  decide +kernel

theorem checkedPart2Row1588Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1588 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1588 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1588Mark03]
  decide +kernel

theorem checkedPart2Row1588Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1588 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1588 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1588Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1588 : indexedFinalGate seedPart2Row1588 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1588) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1588Mark00, checkedPart2Row1588Mark01, checkedPart2Row1588Mark02, checkedPart2Row1588Mark03, checkedPart2Row1588Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1588

theorem checkedPart2Row1589Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1589 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1589 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1589Mark00]
  decide +kernel

theorem checkedPart2Row1589Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1589 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1589 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1589Mark01]
  decide +kernel

theorem checkedPart2Row1589Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1589 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1589 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1589Mark02]
  decide +kernel

theorem checkedPart2Row1589Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1589 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1589 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1589Mark03]
  decide +kernel

theorem checkedPart2Row1589Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1589 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1589 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1589Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1589 : indexedFinalGate seedPart2Row1589 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1589) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1589Mark00, checkedPart2Row1589Mark01, checkedPart2Row1589Mark02, checkedPart2Row1589Mark03, checkedPart2Row1589Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1589

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
