module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0576To0584
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0576Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0576 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0576 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0576Mark00]; decide +kernel

theorem checkedPart2Row0576Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0576 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0576 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0576Mark01]; decide +kernel

theorem checkedPart2Row0576Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0576 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0576 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0576Mark02]; decide +kernel

theorem checkedPart2Row0576Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0576 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0576 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0576Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0576 : indexedFinalGate seedPart2Row0576 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0576) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0576Mark00, checkedPart2Row0576Mark01, checkedPart2Row0576Mark02, checkedPart2Row0576Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0576

theorem checkedPart2Row0577Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0577 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0577 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0577Mark00]; decide +kernel

theorem checkedPart2Row0577Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0577 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0577 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0577Mark01]; decide +kernel

theorem checkedPart2Row0577Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0577 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0577 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0577Mark02]; decide +kernel

theorem checkedPart2Row0577Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0577 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0577 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0577Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0577 : indexedFinalGate seedPart2Row0577 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0577) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0577Mark00, checkedPart2Row0577Mark01, checkedPart2Row0577Mark02, checkedPart2Row0577Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0577

theorem checkedPart2Row0578Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0578 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0578 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0578Mark00]; decide +kernel

theorem checkedPart2Row0578Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0578 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0578 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0578Mark01]; decide +kernel

theorem checkedPart2Row0578Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0578 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0578 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0578Mark02]; decide +kernel

theorem checkedPart2Row0578Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0578 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0578 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0578Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0578 : indexedFinalGate seedPart2Row0578 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0578) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0578Mark00, checkedPart2Row0578Mark01, checkedPart2Row0578Mark02, checkedPart2Row0578Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0578

theorem checkedPart2Row0579Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0579 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0579 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0579Mark00]; decide +kernel

theorem checkedPart2Row0579Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0579 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0579 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0579Mark01]; decide +kernel

theorem checkedPart2Row0579Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0579 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0579 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0579Mark02]; decide +kernel

theorem checkedPart2Row0579Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0579 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0579 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0579Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0579 : indexedFinalGate seedPart2Row0579 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0579) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0579Mark00, checkedPart2Row0579Mark01, checkedPart2Row0579Mark02, checkedPart2Row0579Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0579

theorem checkedPart2Row0580Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0580 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0580 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0580Mark00]; decide +kernel

theorem checkedPart2Row0580Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0580 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0580 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0580Mark01]; decide +kernel

theorem checkedPart2Row0580Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0580 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0580 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0580Mark02]; decide +kernel

theorem checkedPart2Row0580Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0580 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0580 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0580Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0580 : indexedFinalGate seedPart2Row0580 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0580) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0580Mark00, checkedPart2Row0580Mark01, checkedPart2Row0580Mark02, checkedPart2Row0580Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0580

theorem checkedPart2Row0581Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0581 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0581 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0581Mark01]; decide +kernel

theorem checkedPart2Row0581Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0581 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0581 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0581Mark02]; decide +kernel

theorem checkedPart2Row0581Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0581 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0581 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0581Mark03]; decide +kernel

theorem checkedPart2Row0581Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0581 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0581 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0581Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0581 : indexedFinalGate seedPart2Row0581 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0581) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0581Mark01, checkedPart2Row0581Mark02, checkedPart2Row0581Mark03, checkedPart2Row0581Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0581

theorem checkedPart2Row0582Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0582 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0582 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0582Mark00]; decide +kernel

theorem checkedPart2Row0582Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0582 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0582 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0582Mark01]; decide +kernel

theorem checkedPart2Row0582Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0582 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0582 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0582Mark02]; decide +kernel

theorem checkedPart2Row0582Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0582 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0582 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0582Mark03]; decide +kernel

theorem checkedPart2Row0582Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0582 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0582 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0582Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0582 : indexedFinalGate seedPart2Row0582 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0582) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0582Mark00, checkedPart2Row0582Mark01, checkedPart2Row0582Mark02, checkedPart2Row0582Mark03, checkedPart2Row0582Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0582

theorem checkedPart2Row0583Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0583 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0583 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0583Mark00]; decide +kernel

theorem checkedPart2Row0583Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0583 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0583 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0583Mark01]; decide +kernel

theorem checkedPart2Row0583Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0583 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0583 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0583Mark02]; decide +kernel

theorem checkedPart2Row0583Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0583 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0583 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0583Mark03]; decide +kernel

theorem checkedPart2Row0583Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0583 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0583 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0583Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0583 : indexedFinalGate seedPart2Row0583 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0583) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0583Mark00, checkedPart2Row0583Mark01, checkedPart2Row0583Mark02, checkedPart2Row0583Mark03, checkedPart2Row0583Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0583

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
