module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0544To0552
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0544Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0544 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0544 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0544Mark00]; decide +kernel

theorem checkedPart2Row0544Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0544 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0544 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0544Mark01]; decide +kernel

theorem checkedPart2Row0544Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0544 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0544 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0544Mark02]; decide +kernel

theorem checkedPart2Row0544Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0544 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0544 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0544Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0544 : indexedFinalGate seedPart2Row0544 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0544) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0544Mark00, checkedPart2Row0544Mark01, checkedPart2Row0544Mark02, checkedPart2Row0544Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0544

theorem checkedPart2Row0545Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0545 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0545 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0545Mark00]; decide +kernel

theorem checkedPart2Row0545Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0545 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0545 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0545Mark01]; decide +kernel

theorem checkedPart2Row0545Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0545 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0545 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0545Mark02]; decide +kernel

theorem checkedPart2Row0545Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0545 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0545 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0545Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0545 : indexedFinalGate seedPart2Row0545 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0545) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0545Mark00, checkedPart2Row0545Mark01, checkedPart2Row0545Mark02, checkedPart2Row0545Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0545

theorem checkedPart2Row0546Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0546 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0546 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0546Mark00]; decide +kernel

theorem checkedPart2Row0546Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0546 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0546 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0546Mark01]; decide +kernel

theorem checkedPart2Row0546Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0546 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0546 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0546Mark02]; decide +kernel

theorem checkedPart2Row0546Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0546 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0546 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0546Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0546 : indexedFinalGate seedPart2Row0546 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0546) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0546Mark00, checkedPart2Row0546Mark01, checkedPart2Row0546Mark02, checkedPart2Row0546Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0546

theorem checkedPart2Row0547Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0547 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0547 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0547Mark00]; decide +kernel

theorem checkedPart2Row0547Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0547 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0547 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0547Mark01]; decide +kernel

theorem checkedPart2Row0547Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0547 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0547 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0547Mark02]; decide +kernel

theorem checkedPart2Row0547Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0547 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0547 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0547Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0547 : indexedFinalGate seedPart2Row0547 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0547) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0547Mark00, checkedPart2Row0547Mark01, checkedPart2Row0547Mark02, checkedPart2Row0547Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0547

theorem checkedPart2Row0548Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0548 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0548 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0548Mark00]; decide +kernel

theorem checkedPart2Row0548Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0548 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0548 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0548Mark01]; decide +kernel

theorem checkedPart2Row0548Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0548 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0548 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0548Mark02]; decide +kernel

theorem checkedPart2Row0548Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0548 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0548 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0548Mark03]; decide +kernel

theorem checkedPart2Row0548Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0548 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0548 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0548Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0548 : indexedFinalGate seedPart2Row0548 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0548) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0548Mark00, checkedPart2Row0548Mark01, checkedPart2Row0548Mark02, checkedPart2Row0548Mark03, checkedPart2Row0548Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0548

theorem checkedPart2Row0549Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0549 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0549 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0549Mark00]; decide +kernel

theorem checkedPart2Row0549Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0549 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0549 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0549Mark01]; decide +kernel

theorem checkedPart2Row0549Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0549 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0549 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0549Mark02]; decide +kernel

theorem checkedPart2Row0549Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0549 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0549 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0549Mark03]; decide +kernel

theorem checkedPart2Row0549Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0549 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0549 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0549Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0549 : indexedFinalGate seedPart2Row0549 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0549) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0549Mark00, checkedPart2Row0549Mark01, checkedPart2Row0549Mark02, checkedPart2Row0549Mark03, checkedPart2Row0549Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0549

theorem checkedPart2Row0550Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0550 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0550 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0550Mark00]; decide +kernel

theorem checkedPart2Row0550Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0550 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0550 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0550Mark01]; decide +kernel

theorem checkedPart2Row0550Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0550 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0550 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0550Mark02]; decide +kernel

theorem checkedPart2Row0550Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0550 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0550 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0550Mark03]; decide +kernel

theorem checkedPart2Row0550Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0550 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0550 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0550Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0550 : indexedFinalGate seedPart2Row0550 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0550) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0550Mark00, checkedPart2Row0550Mark01, checkedPart2Row0550Mark02, checkedPart2Row0550Mark03, checkedPart2Row0550Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0550

theorem checkedPart2Row0551Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0551 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0551 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0551Mark00]; decide +kernel

theorem checkedPart2Row0551Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0551 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0551 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0551Mark01]; decide +kernel

theorem checkedPart2Row0551Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0551 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0551 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0551Mark02]; decide +kernel

theorem checkedPart2Row0551Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0551 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0551 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0551Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0551 : indexedFinalGate seedPart2Row0551 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0551) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0551Mark00, checkedPart2Row0551Mark01, checkedPart2Row0551Mark02, checkedPart2Row0551Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0551

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
