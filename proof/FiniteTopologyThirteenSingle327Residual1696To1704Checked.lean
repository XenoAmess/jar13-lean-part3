module

public import FiniteTopologyThirteenSingle327Residual1696To1704Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1696Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1696 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1696 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1696Mark00]
  decide +kernel

theorem checkedPart2Row1696Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1696 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1696 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1696Mark01]
  decide +kernel

theorem checkedPart2Row1696Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1696 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1696 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1696Mark02]
  decide +kernel

theorem checkedPart2Row1696Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1696 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1696 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1696Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1696 : indexedFinalGate seedPart2Row1696 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1696) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1696Mark00, checkedPart2Row1696Mark01, checkedPart2Row1696Mark02, checkedPart2Row1696Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1696

theorem checkedPart2Row1697Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1697 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1697 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1697Mark00]
  decide +kernel

theorem checkedPart2Row1697Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1697 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1697 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1697Mark01]
  decide +kernel

theorem checkedPart2Row1697Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1697 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1697 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1697Mark02]
  decide +kernel

theorem checkedPart2Row1697Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1697 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1697 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1697Mark03]
  decide +kernel

theorem checkedPart2Row1697Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1697 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1697 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1697Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1697 : indexedFinalGate seedPart2Row1697 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1697) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1697Mark00, checkedPart2Row1697Mark01, checkedPart2Row1697Mark02, checkedPart2Row1697Mark03, checkedPart2Row1697Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1697

theorem checkedPart2Row1698Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1698 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1698 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1698Mark00]
  decide +kernel

theorem checkedPart2Row1698Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1698 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1698 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1698Mark01]
  decide +kernel

theorem checkedPart2Row1698Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1698 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1698 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1698Mark02]
  decide +kernel

theorem checkedPart2Row1698Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1698 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1698 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1698Mark03]
  decide +kernel

theorem checkedPart2Row1698Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1698 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1698 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1698Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1698 : indexedFinalGate seedPart2Row1698 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1698) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1698Mark00, checkedPart2Row1698Mark01, checkedPart2Row1698Mark02, checkedPart2Row1698Mark03, checkedPart2Row1698Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1698

theorem checkedPart2Row1699Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1699 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1699 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1699Mark00]
  decide +kernel

theorem checkedPart2Row1699Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1699 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1699 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1699Mark01]
  decide +kernel

theorem checkedPart2Row1699Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1699 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1699 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1699Mark02]
  decide +kernel

theorem checkedPart2Row1699Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1699 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1699 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1699Mark03]
  decide +kernel

theorem checkedPart2Row1699Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1699 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1699 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1699Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1699 : indexedFinalGate seedPart2Row1699 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1699) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1699Mark00, checkedPart2Row1699Mark01, checkedPart2Row1699Mark02, checkedPart2Row1699Mark03, checkedPart2Row1699Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1699

theorem checkedPart2Row1700Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1700 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1700 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1700Mark00]
  decide +kernel

theorem checkedPart2Row1700Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1700 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1700 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1700Mark01]
  decide +kernel

theorem checkedPart2Row1700Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1700 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1700 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1700Mark02]
  decide +kernel

theorem checkedPart2Row1700Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1700 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1700 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1700Mark03]
  decide +kernel

theorem checkedPart2Row1700Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1700 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1700 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1700Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1700 : indexedFinalGate seedPart2Row1700 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1700) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1700Mark00, checkedPart2Row1700Mark01, checkedPart2Row1700Mark02, checkedPart2Row1700Mark03, checkedPart2Row1700Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1700

theorem checkedPart2Row1701Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1701 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1701 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1701Mark00]
  decide +kernel

theorem checkedPart2Row1701Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1701 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1701 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1701Mark01]
  decide +kernel

theorem checkedPart2Row1701Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1701 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1701 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1701Mark02]
  decide +kernel

theorem checkedPart2Row1701Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1701 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1701 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1701Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1701 : indexedFinalGate seedPart2Row1701 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1701) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1701Mark00, checkedPart2Row1701Mark01, checkedPart2Row1701Mark02, checkedPart2Row1701Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1701

theorem checkedPart2Row1702Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1702 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1702 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1702Mark00]
  decide +kernel

theorem checkedPart2Row1702Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1702 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1702 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1702Mark01]
  decide +kernel

theorem checkedPart2Row1702Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1702 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1702 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1702Mark02]
  decide +kernel

theorem checkedPart2Row1702Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1702 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1702 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1702Mark03]
  decide +kernel

theorem checkedPart2Row1702Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1702 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1702 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1702Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1702 : indexedFinalGate seedPart2Row1702 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1702) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1702Mark00, checkedPart2Row1702Mark01, checkedPart2Row1702Mark02, checkedPart2Row1702Mark03, checkedPart2Row1702Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1702

theorem checkedPart2Row1703Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1703 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1703 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1703Mark00]
  decide +kernel

theorem checkedPart2Row1703Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1703 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1703 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1703Mark01]
  decide +kernel

theorem checkedPart2Row1703Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1703 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1703 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1703Mark02]
  decide +kernel

theorem checkedPart2Row1703Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1703 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1703 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1703Mark03]
  decide +kernel

theorem checkedPart2Row1703Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1703 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1703 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1703Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1703 : indexedFinalGate seedPart2Row1703 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1703) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1703Mark00, checkedPart2Row1703Mark01, checkedPart2Row1703Mark02, checkedPart2Row1703Mark03, checkedPart2Row1703Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1703

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
