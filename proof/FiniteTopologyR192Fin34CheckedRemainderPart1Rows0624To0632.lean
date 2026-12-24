module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0624To0632
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0624Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0624 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0624 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0624Mark00]; decide +kernel

theorem checkedPart1Row0624Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0624 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0624 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0624Mark01]; decide +kernel

theorem checkedPart1Row0624Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0624 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0624 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0624Mark02]; decide +kernel

theorem checkedPart1Row0624Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0624 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0624 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0624Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0624 : indexedFinalGate seedPart1Row0624 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0624) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0624Mark00, checkedPart1Row0624Mark01, checkedPart1Row0624Mark02, checkedPart1Row0624Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0624

theorem checkedPart1Row0625Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0625 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0625 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0625Mark00]; decide +kernel

theorem checkedPart1Row0625Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0625 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0625 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0625Mark01]; decide +kernel

theorem checkedPart1Row0625Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0625 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0625 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0625Mark02]; decide +kernel

theorem checkedPart1Row0625Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0625 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0625 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0625Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0625 : indexedFinalGate seedPart1Row0625 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0625) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0625Mark00, checkedPart1Row0625Mark01, checkedPart1Row0625Mark02, checkedPart1Row0625Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0625

theorem checkedPart1Row0626Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0626 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0626 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0626Mark00]; decide +kernel

theorem checkedPart1Row0626Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0626 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0626 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0626Mark01]; decide +kernel

theorem checkedPart1Row0626Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0626 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0626 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0626Mark02]; decide +kernel

theorem checkedPart1Row0626Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0626 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0626 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0626Mark03]; decide +kernel

theorem checkedPart1Row0626Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0626 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0626 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0626Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0626 : indexedFinalGate seedPart1Row0626 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0626) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0626Mark00, checkedPart1Row0626Mark01, checkedPart1Row0626Mark02, checkedPart1Row0626Mark03, checkedPart1Row0626Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0626

theorem checkedPart1Row0627Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0627 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0627 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0627Mark00]; decide +kernel

theorem checkedPart1Row0627Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0627 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0627 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0627Mark01]; decide +kernel

theorem checkedPart1Row0627Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0627 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0627 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0627Mark02]; decide +kernel

theorem checkedPart1Row0627Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0627 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0627 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0627Mark03]; decide +kernel

theorem checkedPart1Row0627Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0627 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0627 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0627Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0627 : indexedFinalGate seedPart1Row0627 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0627) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0627Mark00, checkedPart1Row0627Mark01, checkedPart1Row0627Mark02, checkedPart1Row0627Mark03, checkedPart1Row0627Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0627

theorem checkedPart1Row0628Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0628 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0628 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0628Mark00]; decide +kernel

theorem checkedPart1Row0628Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0628 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0628 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0628Mark01]; decide +kernel

theorem checkedPart1Row0628Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0628 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0628 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0628Mark02]; decide +kernel

theorem checkedPart1Row0628Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0628 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0628 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0628Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0628 : indexedFinalGate seedPart1Row0628 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0628) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0628Mark00, checkedPart1Row0628Mark01, checkedPart1Row0628Mark02, checkedPart1Row0628Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0628

theorem checkedPart1Row0629Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0629 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0629 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0629Mark00]; decide +kernel

theorem checkedPart1Row0629Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0629 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0629 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0629Mark01]; decide +kernel

theorem checkedPart1Row0629Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0629 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0629 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0629Mark02]; decide +kernel

theorem checkedPart1Row0629Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0629 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0629 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0629Mark03]; decide +kernel

theorem checkedPart1Row0629Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0629 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0629 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0629Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0629 : indexedFinalGate seedPart1Row0629 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0629) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0629Mark00, checkedPart1Row0629Mark01, checkedPart1Row0629Mark02, checkedPart1Row0629Mark03, checkedPart1Row0629Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0629

theorem checkedPart1Row0630Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0630 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0630 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0630Mark00]; decide +kernel

theorem checkedPart1Row0630Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0630 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0630 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0630Mark01]; decide +kernel

theorem checkedPart1Row0630Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0630 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0630 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0630Mark02]; decide +kernel

theorem checkedPart1Row0630Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0630 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0630 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0630Mark03]; decide +kernel

theorem checkedPart1Row0630Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0630 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0630 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0630Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0630 : indexedFinalGate seedPart1Row0630 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0630) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0630Mark00, checkedPart1Row0630Mark01, checkedPart1Row0630Mark02, checkedPart1Row0630Mark03, checkedPart1Row0630Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0630

theorem checkedPart1Row0631Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0631 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0631 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0631Mark00]; decide +kernel

theorem checkedPart1Row0631Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0631 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0631 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0631Mark01]; decide +kernel

theorem checkedPart1Row0631Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0631 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0631 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0631Mark02]; decide +kernel

theorem checkedPart1Row0631Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0631 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0631 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0631Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0631 : indexedFinalGate seedPart1Row0631 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0631) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0631Mark00, checkedPart1Row0631Mark01, checkedPart1Row0631Mark02, checkedPart1Row0631Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0631

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
