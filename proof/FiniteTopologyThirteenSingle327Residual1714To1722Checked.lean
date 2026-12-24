module

public import FiniteTopologyThirteenSingle327Residual1714To1722Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1714Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1714 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1714 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1714Mark00]
  decide +kernel

theorem checkedPart2Row1714Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1714 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1714 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1714Mark01]
  decide +kernel

theorem checkedPart2Row1714Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1714 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1714 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1714Mark02]
  decide +kernel

theorem checkedPart2Row1714Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1714 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1714 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1714Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1714 : indexedFinalGate seedPart2Row1714 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1714) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1714Mark00, checkedPart2Row1714Mark01, checkedPart2Row1714Mark02, checkedPart2Row1714Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1714

theorem checkedPart2Row1715Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1715 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1715 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1715Mark00]
  decide +kernel

theorem checkedPart2Row1715Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1715 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1715 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1715Mark01]
  decide +kernel

theorem checkedPart2Row1715Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1715 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1715 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1715Mark02]
  decide +kernel

theorem checkedPart2Row1715Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1715 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1715 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1715Mark03]
  decide +kernel

theorem checkedPart2Row1715Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1715 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1715 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1715Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1715 : indexedFinalGate seedPart2Row1715 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1715) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1715Mark00, checkedPart2Row1715Mark01, checkedPart2Row1715Mark02, checkedPart2Row1715Mark03, checkedPart2Row1715Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1715

theorem checkedPart2Row1716Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1716 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1716 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1716Mark00]
  decide +kernel

theorem checkedPart2Row1716Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1716 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1716 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1716Mark01]
  decide +kernel

theorem checkedPart2Row1716Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1716 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1716 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1716Mark02]
  decide +kernel

theorem checkedPart2Row1716Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1716 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1716 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1716Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1716 : indexedFinalGate seedPart2Row1716 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1716) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1716Mark00, checkedPart2Row1716Mark01, checkedPart2Row1716Mark02, checkedPart2Row1716Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1716

theorem checkedPart2Row1717Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1717 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1717 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1717Mark00]
  decide +kernel

theorem checkedPart2Row1717Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1717 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1717 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1717Mark01]
  decide +kernel

theorem checkedPart2Row1717Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1717 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1717 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1717Mark02]
  decide +kernel

theorem checkedPart2Row1717Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1717 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1717 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1717Mark03]
  decide +kernel

theorem checkedPart2Row1717Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1717 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1717 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1717Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1717 : indexedFinalGate seedPart2Row1717 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1717) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1717Mark00, checkedPart2Row1717Mark01, checkedPart2Row1717Mark02, checkedPart2Row1717Mark03, checkedPart2Row1717Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1717

theorem checkedPart2Row1718Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1718 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1718 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1718Mark00]
  decide +kernel

theorem checkedPart2Row1718Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1718 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1718 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1718Mark01]
  decide +kernel

theorem checkedPart2Row1718Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1718 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1718 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1718Mark02]
  decide +kernel

theorem checkedPart2Row1718Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1718 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1718 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1718Mark03]
  decide +kernel

theorem checkedPart2Row1718Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1718 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1718 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1718Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1718 : indexedFinalGate seedPart2Row1718 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1718) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1718Mark00, checkedPart2Row1718Mark01, checkedPart2Row1718Mark02, checkedPart2Row1718Mark03, checkedPart2Row1718Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1718

theorem checkedPart2Row1719Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1719 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1719 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1719Mark00]
  decide +kernel

theorem checkedPart2Row1719Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1719 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1719 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1719Mark01]
  decide +kernel

theorem checkedPart2Row1719Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1719 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1719 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1719Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1719 : indexedFinalGate seedPart2Row1719 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1719) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1719Mark00, checkedPart2Row1719Mark01, checkedPart2Row1719Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1719

theorem checkedPart2Row1720Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1720 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1720 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1720Mark00]
  decide +kernel

theorem checkedPart2Row1720Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1720 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1720 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1720Mark01]
  decide +kernel

theorem checkedPart2Row1720Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1720 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1720 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1720Mark02]
  decide +kernel

theorem checkedPart2Row1720Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1720 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1720 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1720Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1720 : indexedFinalGate seedPart2Row1720 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1720) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1720Mark00, checkedPart2Row1720Mark01, checkedPart2Row1720Mark02, checkedPart2Row1720Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1720

theorem checkedPart2Row1721Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1721 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1721 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1721Mark00]
  decide +kernel

theorem checkedPart2Row1721Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1721 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1721 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1721Mark01]
  decide +kernel

theorem checkedPart2Row1721Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1721 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1721 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1721Mark02]
  decide +kernel

theorem checkedPart2Row1721Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1721 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1721 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1721Mark03]
  decide +kernel

theorem checkedPart2Row1721Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1721 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1721 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1721Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1721 : indexedFinalGate seedPart2Row1721 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1721) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1721Mark00, checkedPart2Row1721Mark01, checkedPart2Row1721Mark02, checkedPart2Row1721Mark03, checkedPart2Row1721Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1721

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
