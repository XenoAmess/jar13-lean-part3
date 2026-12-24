module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0064To0072
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0064Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0064 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0064 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0064Mark00]; decide +kernel

theorem checkedPart2Row0064Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0064 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0064 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0064Mark01]; decide +kernel

theorem checkedPart2Row0064Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0064 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0064 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0064Mark02]; decide +kernel

theorem checkedPart2Row0064Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0064 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0064 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0064Mark03]; decide +kernel

theorem checkedPart2Row0064Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0064 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0064 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0064Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0064 : indexedFinalGate seedPart2Row0064 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0064) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0064Mark00, checkedPart2Row0064Mark01, checkedPart2Row0064Mark02, checkedPart2Row0064Mark03, checkedPart2Row0064Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0064

theorem checkedPart2Row0065Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0065 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0065 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0065Mark00]; decide +kernel

theorem checkedPart2Row0065Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0065 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0065 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0065Mark01]; decide +kernel

theorem checkedPart2Row0065Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0065 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0065 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0065Mark02]; decide +kernel

theorem checkedPart2Row0065Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0065 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0065 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0065Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0065 : indexedFinalGate seedPart2Row0065 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0065) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0065Mark00, checkedPart2Row0065Mark01, checkedPart2Row0065Mark02, checkedPart2Row0065Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0065

theorem checkedPart2Row0066Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0066 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0066 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0066Mark00]; decide +kernel

theorem checkedPart2Row0066Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0066 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0066 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0066Mark01]; decide +kernel

theorem checkedPart2Row0066Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0066 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0066 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0066Mark02]; decide +kernel

theorem checkedPart2Row0066Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0066 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0066 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0066Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0066 : indexedFinalGate seedPart2Row0066 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0066) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0066Mark00, checkedPart2Row0066Mark01, checkedPart2Row0066Mark02, checkedPart2Row0066Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0066

theorem checkedPart2Row0067Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0067 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0067 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0067Mark00]; decide +kernel

theorem checkedPart2Row0067Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0067 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0067 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0067Mark01]; decide +kernel

theorem checkedPart2Row0067Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0067 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0067 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0067Mark02]; decide +kernel

theorem checkedPart2Row0067Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0067 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0067 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0067Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0067 : indexedFinalGate seedPart2Row0067 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0067) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0067Mark00, checkedPart2Row0067Mark01, checkedPart2Row0067Mark02, checkedPart2Row0067Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0067

theorem checkedPart2Row0068Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0068 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0068 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0068Mark00]; decide +kernel

theorem checkedPart2Row0068Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0068 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0068 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0068Mark01]; decide +kernel

theorem checkedPart2Row0068Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0068 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0068 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0068Mark02]; decide +kernel

theorem checkedPart2Row0068Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0068 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0068 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0068Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0068 : indexedFinalGate seedPart2Row0068 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0068) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0068Mark00, checkedPart2Row0068Mark01, checkedPart2Row0068Mark02, checkedPart2Row0068Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0068

theorem checkedPart2Row0069Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0069 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0069 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0069Mark00]; decide +kernel

theorem checkedPart2Row0069Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0069 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0069 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0069Mark01]; decide +kernel

theorem checkedPart2Row0069Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0069 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0069 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0069Mark02]; decide +kernel

theorem checkedPart2Row0069Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0069 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0069 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0069Mark03]; decide +kernel

theorem checkedPart2Row0069Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0069 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0069 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0069Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0069 : indexedFinalGate seedPart2Row0069 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0069) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0069Mark00, checkedPart2Row0069Mark01, checkedPart2Row0069Mark02, checkedPart2Row0069Mark03, checkedPart2Row0069Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0069

theorem checkedPart2Row0070Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0070 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0070 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0070Mark00]; decide +kernel

theorem checkedPart2Row0070Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0070 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0070 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0070Mark01]; decide +kernel

theorem checkedPart2Row0070Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0070 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0070 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0070Mark02]; decide +kernel

theorem checkedPart2Row0070Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0070 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0070 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0070Mark03]; decide +kernel

theorem checkedPart2Row0070Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0070 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0070 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0070Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0070 : indexedFinalGate seedPart2Row0070 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0070) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0070Mark00, checkedPart2Row0070Mark01, checkedPart2Row0070Mark02, checkedPart2Row0070Mark03, checkedPart2Row0070Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0070

theorem checkedPart2Row0071Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0071 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0071 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0071Mark00]; decide +kernel

theorem checkedPart2Row0071Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0071 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0071 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0071Mark01]; decide +kernel

theorem checkedPart2Row0071Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0071 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0071 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0071Mark02]; decide +kernel

theorem checkedPart2Row0071Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0071 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0071 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0071Mark03]; decide +kernel

theorem checkedPart2Row0071Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0071 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0071 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0071Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0071 : indexedFinalGate seedPart2Row0071 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0071) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0071Mark00, checkedPart2Row0071Mark01, checkedPart2Row0071Mark02, checkedPart2Row0071Mark03, checkedPart2Row0071Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0071

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
