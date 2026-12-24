module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0544To0552
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0544Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0544 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0544 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0544Mark00]; decide +kernel

theorem checkedPart1Row0544Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0544 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0544 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0544Mark01]; decide +kernel

theorem checkedPart1Row0544Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0544 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0544 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0544Mark02]; decide +kernel

theorem checkedPart1Row0544Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0544 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0544 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0544Mark03]; decide +kernel

theorem checkedPart1Row0544Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0544 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0544 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0544Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0544 : indexedFinalGate seedPart1Row0544 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0544) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0544Mark00, checkedPart1Row0544Mark01, checkedPart1Row0544Mark02, checkedPart1Row0544Mark03, checkedPart1Row0544Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0544

theorem checkedPart1Row0545Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0545 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0545 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0545Mark00]; decide +kernel

theorem checkedPart1Row0545Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0545 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0545 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0545Mark01]; decide +kernel

theorem checkedPart1Row0545Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0545 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0545 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0545Mark02]; decide +kernel

theorem checkedPart1Row0545Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0545 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0545 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0545Mark03]; decide +kernel

theorem checkedPart1Row0545Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0545 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0545 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0545Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0545 : indexedFinalGate seedPart1Row0545 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0545) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0545Mark00, checkedPart1Row0545Mark01, checkedPart1Row0545Mark02, checkedPart1Row0545Mark03, checkedPart1Row0545Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0545

theorem checkedPart1Row0546Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0546 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0546 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0546Mark00]; decide +kernel

theorem checkedPart1Row0546Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0546 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0546 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0546Mark01]; decide +kernel

theorem checkedPart1Row0546Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0546 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0546 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0546Mark02]; decide +kernel

theorem checkedPart1Row0546Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0546 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0546 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0546Mark03]; decide +kernel

theorem checkedPart1Row0546Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0546 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0546 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0546Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0546 : indexedFinalGate seedPart1Row0546 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0546) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0546Mark00, checkedPart1Row0546Mark01, checkedPart1Row0546Mark02, checkedPart1Row0546Mark03, checkedPart1Row0546Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0546

theorem checkedPart1Row0547Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0547 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0547 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0547Mark00]; decide +kernel

theorem checkedPart1Row0547Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0547 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0547 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0547Mark01]; decide +kernel

theorem checkedPart1Row0547Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0547 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0547 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0547Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0547 : indexedFinalGate seedPart1Row0547 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0547) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0547Mark00, checkedPart1Row0547Mark01, checkedPart1Row0547Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0547

theorem checkedPart1Row0548Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0548 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0548 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0548Mark00]; decide +kernel

theorem checkedPart1Row0548Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0548 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0548 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0548Mark01]; decide +kernel

theorem checkedPart1Row0548Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0548 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0548 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0548Mark02]; decide +kernel

theorem checkedPart1Row0548Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0548 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0548 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0548Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0548 : indexedFinalGate seedPart1Row0548 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0548) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0548Mark00, checkedPart1Row0548Mark01, checkedPart1Row0548Mark02, checkedPart1Row0548Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0548

theorem checkedPart1Row0549Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0549 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0549 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0549Mark00]; decide +kernel

theorem checkedPart1Row0549Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0549 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0549 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0549Mark01]; decide +kernel

theorem checkedPart1Row0549Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0549 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0549 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0549Mark02]; decide +kernel

theorem checkedPart1Row0549Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0549 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0549 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0549Mark03]; decide +kernel

theorem checkedPart1Row0549Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0549 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0549 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0549Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0549 : indexedFinalGate seedPart1Row0549 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0549) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0549Mark00, checkedPart1Row0549Mark01, checkedPart1Row0549Mark02, checkedPart1Row0549Mark03, checkedPart1Row0549Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0549

theorem checkedPart1Row0550Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0550 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0550 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0550Mark00]; decide +kernel

theorem checkedPart1Row0550Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0550 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0550 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0550Mark01]; decide +kernel

theorem checkedPart1Row0550Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0550 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0550 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0550Mark02]; decide +kernel

theorem checkedPart1Row0550Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0550 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0550 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0550Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0550 : indexedFinalGate seedPart1Row0550 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0550) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0550Mark00, checkedPart1Row0550Mark01, checkedPart1Row0550Mark02, checkedPart1Row0550Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0550

theorem checkedPart1Row0551Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0551 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0551 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0551Mark00]; decide +kernel

theorem checkedPart1Row0551Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0551 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0551 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0551Mark01]; decide +kernel

theorem checkedPart1Row0551Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0551 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0551 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0551Mark02]; decide +kernel

theorem checkedPart1Row0551Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0551 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0551 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0551Mark03]; decide +kernel

theorem checkedPart1Row0551Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0551 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0551 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0551Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0551 : indexedFinalGate seedPart1Row0551 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0551) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0551Mark00, checkedPart1Row0551Mark01, checkedPart1Row0551Mark02, checkedPart1Row0551Mark03, checkedPart1Row0551Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0551

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
