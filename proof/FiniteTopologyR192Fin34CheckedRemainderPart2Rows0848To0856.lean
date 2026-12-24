module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0848To0856
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0848Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0848 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0848 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0848Mark01]; decide +kernel

theorem checkedPart2Row0848Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0848 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0848 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0848Mark02]; decide +kernel

theorem checkedPart2Row0848Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0848 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0848 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0848Mark03]; decide +kernel

theorem checkedPart2Row0848Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0848 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0848 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0848Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0848 : indexedFinalGate seedPart2Row0848 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0848) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0848Mark01, checkedPart2Row0848Mark02, checkedPart2Row0848Mark03, checkedPart2Row0848Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0848

theorem checkedPart2Row0849Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0849 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0849 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0849Mark00]; decide +kernel

theorem checkedPart2Row0849Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0849 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0849 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0849Mark01]; decide +kernel

theorem checkedPart2Row0849Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0849 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0849 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0849Mark02]; decide +kernel

theorem checkedPart2Row0849Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0849 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0849 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0849Mark03]; decide +kernel

theorem checkedPart2Row0849Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0849 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0849 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0849Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0849 : indexedFinalGate seedPart2Row0849 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0849) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0849Mark00, checkedPart2Row0849Mark01, checkedPart2Row0849Mark02, checkedPart2Row0849Mark03, checkedPart2Row0849Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0849

theorem checkedPart2Row0850Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0850 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0850 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0850Mark00]; decide +kernel

theorem checkedPart2Row0850Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0850 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0850 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0850Mark01]; decide +kernel

theorem checkedPart2Row0850Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0850 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0850 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0850Mark02]; decide +kernel

theorem checkedPart2Row0850Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0850 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0850 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0850Mark03]; decide +kernel

theorem checkedPart2Row0850Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0850 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0850 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0850Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0850 : indexedFinalGate seedPart2Row0850 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0850) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0850Mark00, checkedPart2Row0850Mark01, checkedPart2Row0850Mark02, checkedPart2Row0850Mark03, checkedPart2Row0850Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0850

theorem checkedPart2Row0851Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0851 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0851 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0851Mark00]; decide +kernel

theorem checkedPart2Row0851Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0851 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0851 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0851Mark01]; decide +kernel

theorem checkedPart2Row0851Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0851 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0851 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0851Mark02]; decide +kernel

theorem checkedPart2Row0851Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0851 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0851 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0851Mark03]; decide +kernel

theorem checkedPart2Row0851Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0851 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0851 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0851Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0851 : indexedFinalGate seedPart2Row0851 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0851) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0851Mark00, checkedPart2Row0851Mark01, checkedPart2Row0851Mark02, checkedPart2Row0851Mark03, checkedPart2Row0851Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0851

theorem checkedPart2Row0852Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0852 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0852 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0852Mark00]; decide +kernel

theorem checkedPart2Row0852Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0852 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0852 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0852Mark01]; decide +kernel

theorem checkedPart2Row0852Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0852 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0852 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0852Mark02]; decide +kernel

theorem checkedPart2Row0852Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0852 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0852 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0852Mark03]; decide +kernel

theorem checkedPart2Row0852Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0852 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0852 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0852Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0852 : indexedFinalGate seedPart2Row0852 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0852) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0852Mark00, checkedPart2Row0852Mark01, checkedPart2Row0852Mark02, checkedPart2Row0852Mark03, checkedPart2Row0852Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0852

theorem checkedPart2Row0853Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0853 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0853 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0853Mark01]; decide +kernel

theorem checkedPart2Row0853Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0853 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0853 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0853Mark02]; decide +kernel

theorem checkedPart2Row0853Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0853 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0853 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0853Mark03]; decide +kernel

theorem checkedPart2Row0853Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0853 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0853 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0853Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0853 : indexedFinalGate seedPart2Row0853 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0853) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0853Mark01, checkedPart2Row0853Mark02, checkedPart2Row0853Mark03, checkedPart2Row0853Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0853

theorem checkedPart2Row0854Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0854 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0854 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0854Mark00]; decide +kernel

theorem checkedPart2Row0854Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0854 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0854 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0854Mark01]; decide +kernel

theorem checkedPart2Row0854Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0854 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0854 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0854Mark02]; decide +kernel

theorem checkedPart2Row0854Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0854 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0854 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0854Mark03]; decide +kernel

theorem checkedPart2Row0854Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0854 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0854 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0854Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0854 : indexedFinalGate seedPart2Row0854 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0854) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0854Mark00, checkedPart2Row0854Mark01, checkedPart2Row0854Mark02, checkedPart2Row0854Mark03, checkedPart2Row0854Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0854

theorem checkedPart2Row0855Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0855 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0855 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0855Mark00]; decide +kernel

theorem checkedPart2Row0855Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0855 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0855 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0855Mark01]; decide +kernel

theorem checkedPart2Row0855Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0855 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0855 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0855Mark02]; decide +kernel

theorem checkedPart2Row0855Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0855 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0855 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0855Mark03]; decide +kernel

theorem checkedPart2Row0855Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0855 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0855 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0855Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0855 : indexedFinalGate seedPart2Row0855 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0855) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0855Mark00, checkedPart2Row0855Mark01, checkedPart2Row0855Mark02, checkedPart2Row0855Mark03, checkedPart2Row0855Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0855

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
