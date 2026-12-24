module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0656To0664
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0656Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0656 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0656 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0656Mark00]; decide +kernel

theorem checkedPart2Row0656Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0656 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0656 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0656Mark01]; decide +kernel

theorem checkedPart2Row0656Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0656 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0656 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0656Mark02]; decide +kernel

theorem checkedPart2Row0656Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0656 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0656 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0656Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0656 : indexedFinalGate seedPart2Row0656 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0656) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0656Mark00, checkedPart2Row0656Mark01, checkedPart2Row0656Mark02, checkedPart2Row0656Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0656

theorem checkedPart2Row0657Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0657 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0657 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0657Mark00]; decide +kernel

theorem checkedPart2Row0657Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0657 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0657 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0657Mark01]; decide +kernel

theorem checkedPart2Row0657Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0657 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0657 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0657Mark02]; decide +kernel

theorem checkedPart2Row0657Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0657 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0657 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0657Mark03]; decide +kernel

theorem checkedPart2Row0657Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0657 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0657 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0657Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0657 : indexedFinalGate seedPart2Row0657 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0657) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0657Mark00, checkedPart2Row0657Mark01, checkedPart2Row0657Mark02, checkedPart2Row0657Mark03, checkedPart2Row0657Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0657

theorem checkedPart2Row0658Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0658 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0658 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0658Mark00]; decide +kernel

theorem checkedPart2Row0658Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0658 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0658 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0658Mark01]; decide +kernel

theorem checkedPart2Row0658Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0658 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0658 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0658Mark02]; decide +kernel

theorem checkedPart2Row0658Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0658 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0658 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0658Mark03]; decide +kernel

theorem checkedPart2Row0658Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0658 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0658 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0658Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0658 : indexedFinalGate seedPart2Row0658 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0658) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0658Mark00, checkedPart2Row0658Mark01, checkedPart2Row0658Mark02, checkedPart2Row0658Mark03, checkedPart2Row0658Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0658

theorem checkedPart2Row0659Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0659 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0659 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0659Mark00]; decide +kernel

theorem checkedPart2Row0659Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0659 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0659 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0659Mark01]; decide +kernel

theorem checkedPart2Row0659Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0659 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0659 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0659Mark02]; decide +kernel

theorem checkedPart2Row0659Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0659 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0659 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0659Mark03]; decide +kernel

theorem checkedPart2Row0659Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0659 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0659 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0659Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0659 : indexedFinalGate seedPart2Row0659 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0659) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0659Mark00, checkedPart2Row0659Mark01, checkedPart2Row0659Mark02, checkedPart2Row0659Mark03, checkedPart2Row0659Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0659

theorem checkedPart2Row0660Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0660 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0660 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0660Mark00]; decide +kernel

theorem checkedPart2Row0660Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0660 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0660 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0660Mark01]; decide +kernel

theorem checkedPart2Row0660Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0660 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0660 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0660Mark02]; decide +kernel

theorem checkedPart2Row0660Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0660 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0660 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0660Mark03]; decide +kernel

theorem checkedPart2Row0660Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0660 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0660 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0660Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0660 : indexedFinalGate seedPart2Row0660 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0660) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0660Mark00, checkedPart2Row0660Mark01, checkedPart2Row0660Mark02, checkedPart2Row0660Mark03, checkedPart2Row0660Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0660

theorem checkedPart2Row0661Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0661 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0661 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0661Mark00]; decide +kernel

theorem checkedPart2Row0661Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0661 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0661 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0661Mark01]; decide +kernel

theorem checkedPart2Row0661Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0661 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0661 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0661Mark02]; decide +kernel

theorem checkedPart2Row0661Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0661 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0661 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0661Mark03]; decide +kernel

theorem checkedPart2Row0661Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0661 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0661 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0661Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0661 : indexedFinalGate seedPart2Row0661 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0661) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0661Mark00, checkedPart2Row0661Mark01, checkedPart2Row0661Mark02, checkedPart2Row0661Mark03, checkedPart2Row0661Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0661

theorem checkedPart2Row0662Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0662 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0662 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0662Mark00]; decide +kernel

theorem checkedPart2Row0662Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0662 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0662 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0662Mark01]; decide +kernel

theorem checkedPart2Row0662Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0662 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0662 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0662Mark02]; decide +kernel

theorem checkedPart2Row0662Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0662 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0662 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0662Mark03]; decide +kernel

theorem checkedPart2Row0662Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0662 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0662 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0662Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0662 : indexedFinalGate seedPart2Row0662 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0662) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0662Mark00, checkedPart2Row0662Mark01, checkedPart2Row0662Mark02, checkedPart2Row0662Mark03, checkedPart2Row0662Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0662

theorem checkedPart2Row0663Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0663 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0663 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0663Mark00]; decide +kernel

theorem checkedPart2Row0663Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0663 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0663 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0663Mark01]; decide +kernel

theorem checkedPart2Row0663Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0663 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0663 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0663Mark02]; decide +kernel

theorem checkedPart2Row0663Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0663 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0663 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0663Mark03]; decide +kernel

theorem checkedPart2Row0663Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0663 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0663 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0663Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0663 : indexedFinalGate seedPart2Row0663 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0663) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0663Mark00, checkedPart2Row0663Mark01, checkedPart2Row0663Mark02, checkedPart2Row0663Mark03, checkedPart2Row0663Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0663

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
