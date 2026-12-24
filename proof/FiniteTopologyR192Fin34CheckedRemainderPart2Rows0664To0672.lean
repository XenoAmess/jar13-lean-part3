module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0664To0672
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0664Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0664 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0664 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0664Mark00]; decide +kernel

theorem checkedPart2Row0664Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0664 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0664 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0664Mark01]; decide +kernel

theorem checkedPart2Row0664Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0664 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0664 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0664Mark02]; decide +kernel

theorem checkedPart2Row0664Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0664 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0664 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0664Mark03]; decide +kernel

theorem checkedPart2Row0664Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0664 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0664 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0664Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0664 : indexedFinalGate seedPart2Row0664 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0664) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0664Mark00, checkedPart2Row0664Mark01, checkedPart2Row0664Mark02, checkedPart2Row0664Mark03, checkedPart2Row0664Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0664

theorem checkedPart2Row0665Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0665 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0665 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0665Mark00]; decide +kernel

theorem checkedPart2Row0665Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0665 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0665 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0665Mark01]; decide +kernel

theorem checkedPart2Row0665Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0665 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0665 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0665Mark02]; decide +kernel

theorem checkedPart2Row0665Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0665 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0665 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0665Mark03]; decide +kernel

theorem checkedPart2Row0665Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0665 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0665 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0665Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0665 : indexedFinalGate seedPart2Row0665 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0665) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0665Mark00, checkedPart2Row0665Mark01, checkedPart2Row0665Mark02, checkedPart2Row0665Mark03, checkedPart2Row0665Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0665

theorem checkedPart2Row0666Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0666 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0666 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0666Mark00]; decide +kernel

theorem checkedPart2Row0666Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0666 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0666 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0666Mark01]; decide +kernel

theorem checkedPart2Row0666Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0666 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0666 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0666Mark02]; decide +kernel

theorem checkedPart2Row0666Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0666 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0666 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0666Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0666 : indexedFinalGate seedPart2Row0666 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0666) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0666Mark00, checkedPart2Row0666Mark01, checkedPart2Row0666Mark02, checkedPart2Row0666Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0666

theorem checkedPart2Row0667Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0667 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0667 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0667Mark00]; decide +kernel

theorem checkedPart2Row0667Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0667 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0667 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0667Mark01]; decide +kernel

theorem checkedPart2Row0667Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0667 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0667 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0667Mark02]; decide +kernel

theorem checkedPart2Row0667Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0667 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0667 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0667Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0667 : indexedFinalGate seedPart2Row0667 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0667) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0667Mark00, checkedPart2Row0667Mark01, checkedPart2Row0667Mark02, checkedPart2Row0667Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0667

theorem checkedPart2Row0668Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0668 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0668 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0668Mark00]; decide +kernel

theorem checkedPart2Row0668Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0668 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0668 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0668Mark01]; decide +kernel

theorem checkedPart2Row0668Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0668 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0668 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0668Mark02]; decide +kernel

theorem checkedPart2Row0668Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0668 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0668 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0668Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0668 : indexedFinalGate seedPart2Row0668 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0668) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0668Mark00, checkedPart2Row0668Mark01, checkedPart2Row0668Mark02, checkedPart2Row0668Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0668

theorem checkedPart2Row0669Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0669 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0669 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0669Mark00]; decide +kernel

theorem checkedPart2Row0669Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0669 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0669 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0669Mark01]; decide +kernel

theorem checkedPart2Row0669Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0669 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0669 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0669Mark02]; decide +kernel

theorem checkedPart2Row0669Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0669 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0669 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0669Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0669 : indexedFinalGate seedPart2Row0669 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0669) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0669Mark00, checkedPart2Row0669Mark01, checkedPart2Row0669Mark02, checkedPart2Row0669Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0669

theorem checkedPart2Row0670Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0670 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0670 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0670Mark00]; decide +kernel

theorem checkedPart2Row0670Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0670 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0670 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0670Mark01]; decide +kernel

theorem checkedPart2Row0670Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0670 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0670 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0670Mark02]; decide +kernel

theorem checkedPart2Row0670Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0670 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0670 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0670Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0670 : indexedFinalGate seedPart2Row0670 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0670) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0670Mark00, checkedPart2Row0670Mark01, checkedPart2Row0670Mark02, checkedPart2Row0670Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0670

theorem checkedPart2Row0671Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0671 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0671 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0671Mark00]; decide +kernel

theorem checkedPart2Row0671Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0671 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0671 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0671Mark01]; decide +kernel

theorem checkedPart2Row0671Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0671 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0671 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0671Mark02]; decide +kernel

theorem checkedPart2Row0671Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0671 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0671 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0671Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0671 : indexedFinalGate seedPart2Row0671 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0671) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0671Mark00, checkedPart2Row0671Mark01, checkedPart2Row0671Mark02, checkedPart2Row0671Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0671

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
