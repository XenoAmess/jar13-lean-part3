module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0696To0704
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0696Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0696 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0696 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0696Mark00]; decide +kernel

theorem checkedPart2Row0696Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0696 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0696 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0696Mark01]; decide +kernel

theorem checkedPart2Row0696Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0696 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0696 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0696Mark02]; decide +kernel

theorem checkedPart2Row0696Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0696 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0696 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0696Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0696 : indexedFinalGate seedPart2Row0696 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0696) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0696Mark00, checkedPart2Row0696Mark01, checkedPart2Row0696Mark02, checkedPart2Row0696Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0696

theorem checkedPart2Row0697Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0697 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0697 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0697Mark00]; decide +kernel

theorem checkedPart2Row0697Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0697 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0697 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0697Mark01]; decide +kernel

theorem checkedPart2Row0697Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0697 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0697 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0697Mark02]; decide +kernel

theorem checkedPart2Row0697Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0697 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0697 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0697Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0697 : indexedFinalGate seedPart2Row0697 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0697) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0697Mark00, checkedPart2Row0697Mark01, checkedPart2Row0697Mark02, checkedPart2Row0697Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0697

theorem checkedPart2Row0698Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0698 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0698 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0698Mark00]; decide +kernel

theorem checkedPart2Row0698Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0698 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0698 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0698Mark01]; decide +kernel

theorem checkedPart2Row0698Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0698 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0698 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0698Mark02]; decide +kernel

theorem checkedPart2Row0698Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0698 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0698 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0698Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0698 : indexedFinalGate seedPart2Row0698 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0698) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0698Mark00, checkedPart2Row0698Mark01, checkedPart2Row0698Mark02, checkedPart2Row0698Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0698

theorem checkedPart2Row0699Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0699 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0699 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0699Mark00]; decide +kernel

theorem checkedPart2Row0699Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0699 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0699 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0699Mark01]; decide +kernel

theorem checkedPart2Row0699Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0699 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0699 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0699Mark02]; decide +kernel

theorem checkedPart2Row0699Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0699 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0699 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0699Mark03]; decide +kernel

theorem checkedPart2Row0699Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0699 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0699 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0699Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0699 : indexedFinalGate seedPart2Row0699 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0699) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0699Mark00, checkedPart2Row0699Mark01, checkedPart2Row0699Mark02, checkedPart2Row0699Mark03, checkedPart2Row0699Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0699

theorem checkedPart2Row0700Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0700 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0700 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0700Mark00]; decide +kernel

theorem checkedPart2Row0700Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0700 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0700 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0700Mark01]; decide +kernel

theorem checkedPart2Row0700Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0700 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0700 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0700Mark02]; decide +kernel

theorem checkedPart2Row0700Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0700 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0700 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0700Mark03]; decide +kernel

theorem checkedPart2Row0700Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0700 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0700 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0700Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0700 : indexedFinalGate seedPart2Row0700 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0700) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0700Mark00, checkedPart2Row0700Mark01, checkedPart2Row0700Mark02, checkedPart2Row0700Mark03, checkedPart2Row0700Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0700

theorem checkedPart2Row0701Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0701 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0701 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0701Mark00]; decide +kernel

theorem checkedPart2Row0701Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0701 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0701 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0701Mark01]; decide +kernel

theorem checkedPart2Row0701Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0701 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0701 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0701Mark02]; decide +kernel

theorem checkedPart2Row0701Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0701 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0701 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0701Mark03]; decide +kernel

theorem checkedPart2Row0701Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0701 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0701 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0701Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0701 : indexedFinalGate seedPart2Row0701 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0701) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0701Mark00, checkedPart2Row0701Mark01, checkedPart2Row0701Mark02, checkedPart2Row0701Mark03, checkedPart2Row0701Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0701

theorem checkedPart2Row0702Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0702 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0702 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0702Mark00]; decide +kernel

theorem checkedPart2Row0702Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0702 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0702 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0702Mark01]; decide +kernel

theorem checkedPart2Row0702Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0702 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0702 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0702Mark02]; decide +kernel

theorem checkedPart2Row0702Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0702 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0702 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0702Mark03]; decide +kernel

theorem checkedPart2Row0702Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0702 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0702 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0702Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0702 : indexedFinalGate seedPart2Row0702 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0702) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0702Mark00, checkedPart2Row0702Mark01, checkedPart2Row0702Mark02, checkedPart2Row0702Mark03, checkedPart2Row0702Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0702

theorem checkedPart2Row0703Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0703 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0703 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0703Mark00]; decide +kernel

theorem checkedPart2Row0703Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0703 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0703 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0703Mark01]; decide +kernel

theorem checkedPart2Row0703Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0703 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0703 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0703Mark02]; decide +kernel

theorem checkedPart2Row0703Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0703 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0703 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0703Mark03]; decide +kernel

theorem checkedPart2Row0703Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0703 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0703 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0703Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0703 : indexedFinalGate seedPart2Row0703 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0703) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0703Mark00, checkedPart2Row0703Mark01, checkedPart2Row0703Mark02, checkedPart2Row0703Mark03, checkedPart2Row0703Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0703

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
