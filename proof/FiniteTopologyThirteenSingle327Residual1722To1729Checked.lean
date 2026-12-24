module

public import FiniteTopologyThirteenSingle327Residual1722To1729Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1722Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1722 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1722 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1722Mark00]
  decide +kernel

theorem checkedPart2Row1722Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1722 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1722 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1722Mark01]
  decide +kernel

theorem checkedPart2Row1722Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1722 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1722 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1722Mark02]
  decide +kernel

theorem checkedPart2Row1722Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1722 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1722 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1722Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1722 : indexedFinalGate seedPart2Row1722 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1722) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1722Mark00, checkedPart2Row1722Mark01, checkedPart2Row1722Mark02, checkedPart2Row1722Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1722

theorem checkedPart2Row1723Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1723 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1723 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1723Mark00]
  decide +kernel

theorem checkedPart2Row1723Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1723 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1723 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1723Mark01]
  decide +kernel

theorem checkedPart2Row1723Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1723 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1723 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1723Mark02]
  decide +kernel

theorem checkedPart2Row1723Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1723 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1723 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1723Mark03]
  decide +kernel

theorem checkedPart2Row1723Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1723 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1723 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1723Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1723 : indexedFinalGate seedPart2Row1723 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1723) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1723Mark00, checkedPart2Row1723Mark01, checkedPart2Row1723Mark02, checkedPart2Row1723Mark03, checkedPart2Row1723Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1723

theorem checkedPart2Row1724Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1724 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1724 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1724Mark00]
  decide +kernel

theorem checkedPart2Row1724Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1724 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1724 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1724Mark01]
  decide +kernel

theorem checkedPart2Row1724Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1724 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1724 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1724Mark02]
  decide +kernel

theorem checkedPart2Row1724Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1724 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1724 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1724Mark03]
  decide +kernel

theorem checkedPart2Row1724Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1724 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1724 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1724Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1724 : indexedFinalGate seedPart2Row1724 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1724) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1724Mark00, checkedPart2Row1724Mark01, checkedPart2Row1724Mark02, checkedPart2Row1724Mark03, checkedPart2Row1724Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1724

theorem checkedPart2Row1725Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1725 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1725 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1725Mark00]
  decide +kernel

theorem checkedPart2Row1725Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1725 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1725 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1725Mark01]
  decide +kernel

theorem checkedPart2Row1725Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1725 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1725 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1725Mark02]
  decide +kernel

theorem checkedPart2Row1725Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1725 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1725 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1725Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1725 : indexedFinalGate seedPart2Row1725 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1725) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1725Mark00, checkedPart2Row1725Mark01, checkedPart2Row1725Mark02, checkedPart2Row1725Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1725

theorem checkedPart2Row1726Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1726 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1726 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1726Mark00]
  decide +kernel

theorem checkedPart2Row1726Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1726 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1726 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1726Mark01]
  decide +kernel

theorem checkedPart2Row1726Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1726 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1726 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1726Mark02]
  decide +kernel

theorem checkedPart2Row1726Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1726 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1726 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1726Mark03]
  decide +kernel

theorem checkedPart2Row1726Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1726 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1726 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1726Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1726 : indexedFinalGate seedPart2Row1726 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1726) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1726Mark00, checkedPart2Row1726Mark01, checkedPart2Row1726Mark02, checkedPart2Row1726Mark03, checkedPart2Row1726Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1726

theorem checkedPart2Row1727Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1727 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1727 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1727Mark00]
  decide +kernel

theorem checkedPart2Row1727Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1727 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1727 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1727Mark01]
  decide +kernel

theorem checkedPart2Row1727Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1727 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1727 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1727Mark02]
  decide +kernel

theorem checkedPart2Row1727Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1727 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1727 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1727Mark03]
  decide +kernel

theorem checkedPart2Row1727Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1727 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1727 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1727Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1727 : indexedFinalGate seedPart2Row1727 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1727) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1727Mark00, checkedPart2Row1727Mark01, checkedPart2Row1727Mark02, checkedPart2Row1727Mark03, checkedPart2Row1727Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1727

theorem checkedPart2Row1728Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1728 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1728 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1728Mark00]
  decide +kernel

theorem checkedPart2Row1728Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1728 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1728 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1728Mark01]
  decide +kernel

theorem checkedPart2Row1728Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1728 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1728 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1728Mark02]
  decide +kernel

theorem checkedPart2Row1728Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1728 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1728 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1728Mark03]
  decide +kernel

theorem checkedPart2Row1728Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1728 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1728 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1728Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1728 : indexedFinalGate seedPart2Row1728 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1728) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1728Mark00, checkedPart2Row1728Mark01, checkedPart2Row1728Mark02, checkedPart2Row1728Mark03, checkedPart2Row1728Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1728

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
