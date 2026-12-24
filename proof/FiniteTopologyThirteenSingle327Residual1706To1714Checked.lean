module

public import FiniteTopologyThirteenSingle327Residual1706To1714Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1706Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1706 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1706 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1706Mark00]
  decide +kernel

theorem checkedPart2Row1706Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1706 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1706 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1706Mark01]
  decide +kernel

theorem checkedPart2Row1706Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1706 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1706 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1706Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1706 : indexedFinalGate seedPart2Row1706 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1706) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1706Mark00, checkedPart2Row1706Mark01, checkedPart2Row1706Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1706

theorem checkedPart2Row1707Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1707 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1707 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1707Mark00]
  decide +kernel

theorem checkedPart2Row1707Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1707 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1707 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1707Mark01]
  decide +kernel

theorem checkedPart2Row1707Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1707 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1707 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1707Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1707 : indexedFinalGate seedPart2Row1707 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1707) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1707Mark00, checkedPart2Row1707Mark01, checkedPart2Row1707Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1707

theorem checkedPart2Row1708Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1708 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1708 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1708Mark00]
  decide +kernel

theorem checkedPart2Row1708Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1708 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1708 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1708Mark01]
  decide +kernel

theorem checkedPart2Row1708Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1708 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1708 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1708Mark02]
  decide +kernel

theorem checkedPart2Row1708Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1708 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1708 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1708Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1708 : indexedFinalGate seedPart2Row1708 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1708) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1708Mark00, checkedPart2Row1708Mark01, checkedPart2Row1708Mark02, checkedPart2Row1708Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1708

theorem checkedPart2Row1709Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1709 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1709 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1709Mark00]
  decide +kernel

theorem checkedPart2Row1709Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1709 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1709 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1709Mark01]
  decide +kernel

theorem checkedPart2Row1709Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1709 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1709 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1709Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1709 : indexedFinalGate seedPart2Row1709 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1709) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1709Mark00, checkedPart2Row1709Mark01, checkedPart2Row1709Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1709

theorem checkedPart2Row1710Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1710 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1710 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1710Mark00]
  decide +kernel

theorem checkedPart2Row1710Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1710 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1710 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1710Mark01]
  decide +kernel

theorem checkedPart2Row1710Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1710 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1710 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1710Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1710 : indexedFinalGate seedPart2Row1710 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1710) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1710Mark00, checkedPart2Row1710Mark01, checkedPart2Row1710Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1710

theorem checkedPart2Row1711Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1711 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1711 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1711Mark00]
  decide +kernel

theorem checkedPart2Row1711Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1711 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1711 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1711Mark01]
  decide +kernel

theorem checkedPart2Row1711Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1711 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1711 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1711Mark02]
  decide +kernel

theorem checkedPart2Row1711Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1711 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1711 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1711Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1711 : indexedFinalGate seedPart2Row1711 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1711) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1711Mark00, checkedPart2Row1711Mark01, checkedPart2Row1711Mark02, checkedPart2Row1711Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1711

theorem checkedPart2Row1712Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1712 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1712 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1712Mark00]
  decide +kernel

theorem checkedPart2Row1712Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1712 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1712 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1712Mark01]
  decide +kernel

theorem checkedPart2Row1712Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1712 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1712 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1712Mark02]
  decide +kernel

theorem checkedPart2Row1712Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1712 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1712 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1712Mark03]
  decide +kernel

theorem checkedPart2Row1712Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1712 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1712 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1712Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1712 : indexedFinalGate seedPart2Row1712 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1712) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1712Mark00, checkedPart2Row1712Mark01, checkedPart2Row1712Mark02, checkedPart2Row1712Mark03, checkedPart2Row1712Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1712

theorem checkedPart2Row1713Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1713 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1713 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1713Mark00]
  decide +kernel

theorem checkedPart2Row1713Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1713 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1713 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1713Mark01]
  decide +kernel

theorem checkedPart2Row1713Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1713 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1713 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1713Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1713 : indexedFinalGate seedPart2Row1713 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1713) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1713Mark00, checkedPart2Row1713Mark01, checkedPart2Row1713Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1713

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
