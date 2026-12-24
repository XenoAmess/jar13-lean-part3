module

public import FiniteTopologyThirteenSingle327Residual1757To1765Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1757Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1757 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1757 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1757Mark00]
  decide +kernel

theorem checkedPart2Row1757Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1757 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1757 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1757Mark01]
  decide +kernel

theorem checkedPart2Row1757Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1757 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1757 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1757Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1757 : indexedFinalGate seedPart2Row1757 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1757) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1757Mark00, checkedPart2Row1757Mark01, checkedPart2Row1757Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1757

theorem checkedPart2Row1758Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1758 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1758 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1758Mark00]
  decide +kernel

theorem checkedPart2Row1758Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1758 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1758 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1758Mark01]
  decide +kernel

theorem checkedPart2Row1758Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1758 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1758 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1758Mark02]
  decide +kernel

theorem checkedPart2Row1758Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1758 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1758 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1758Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1758 : indexedFinalGate seedPart2Row1758 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1758) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1758Mark00, checkedPart2Row1758Mark01, checkedPart2Row1758Mark02, checkedPart2Row1758Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1758

theorem checkedPart2Row1759Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1759 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1759 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1759Mark00]
  decide +kernel

theorem checkedPart2Row1759Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1759 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1759 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1759Mark01]
  decide +kernel

theorem checkedPart2Row1759Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1759 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1759 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1759Mark02]
  decide +kernel

theorem checkedPart2Row1759Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1759 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1759 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1759Mark03]
  decide +kernel

theorem checkedPart2Row1759Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1759 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1759 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1759Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1759 : indexedFinalGate seedPart2Row1759 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1759) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1759Mark00, checkedPart2Row1759Mark01, checkedPart2Row1759Mark02, checkedPart2Row1759Mark03, checkedPart2Row1759Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1759

theorem checkedPart2Row1760Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1760 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1760 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1760Mark00]
  decide +kernel

theorem checkedPart2Row1760Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1760 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1760 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1760Mark01]
  decide +kernel

theorem checkedPart2Row1760Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1760 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1760 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1760Mark02]
  decide +kernel

theorem checkedPart2Row1760Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1760 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1760 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1760Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1760 : indexedFinalGate seedPart2Row1760 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1760) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1760Mark00, checkedPart2Row1760Mark01, checkedPart2Row1760Mark02, checkedPart2Row1760Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1760

theorem checkedPart2Row1761Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1761 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1761 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1761Mark00]
  decide +kernel

theorem checkedPart2Row1761Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1761 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1761 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1761Mark01]
  decide +kernel

theorem checkedPart2Row1761Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1761 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1761 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1761Mark02]
  decide +kernel

theorem checkedPart2Row1761Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1761 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1761 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1761Mark03]
  decide +kernel

theorem checkedPart2Row1761Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1761 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1761 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1761Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1761 : indexedFinalGate seedPart2Row1761 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1761) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1761Mark00, checkedPart2Row1761Mark01, checkedPart2Row1761Mark02, checkedPart2Row1761Mark03, checkedPart2Row1761Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1761

theorem checkedPart2Row1762Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1762 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1762 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1762Mark00]
  decide +kernel

theorem checkedPart2Row1762Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1762 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1762 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1762Mark01]
  decide +kernel

theorem checkedPart2Row1762Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1762 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1762 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1762Mark02]
  decide +kernel

theorem checkedPart2Row1762Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1762 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1762 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1762Mark03]
  decide +kernel

theorem checkedPart2Row1762Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1762 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1762 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1762Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1762 : indexedFinalGate seedPart2Row1762 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1762) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1762Mark00, checkedPart2Row1762Mark01, checkedPart2Row1762Mark02, checkedPart2Row1762Mark03, checkedPart2Row1762Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1762

theorem checkedPart2Row1763Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1763 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1763 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1763Mark01]
  decide +kernel

theorem checkedPart2Row1763Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1763 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1763 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1763Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1763 : indexedFinalGate seedPart2Row1763 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1763) =
      ([1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1763Mark01, checkedPart2Row1763Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1763

theorem checkedPart2Row1764Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1764 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1764 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1764Mark00]
  decide +kernel

theorem checkedPart2Row1764Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1764 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1764 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1764Mark01]
  decide +kernel

theorem checkedPart2Row1764Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1764 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1764 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1764Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1764 : indexedFinalGate seedPart2Row1764 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1764) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1764Mark00, checkedPart2Row1764Mark01, checkedPart2Row1764Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1764

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
