module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0040To0048
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0040Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0040 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0040 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0040Mark00]; decide +kernel

theorem checkedPart2Row0040Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0040 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0040 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0040Mark01]; decide +kernel

theorem checkedPart2Row0040Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0040 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0040 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0040Mark02]; decide +kernel

theorem checkedPart2Row0040Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0040 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0040 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0040Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0040 : indexedFinalGate seedPart2Row0040 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0040) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0040Mark00, checkedPart2Row0040Mark01, checkedPart2Row0040Mark02, checkedPart2Row0040Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0040

theorem checkedPart2Row0041Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0041 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0041 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0041Mark00]; decide +kernel

theorem checkedPart2Row0041Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0041 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0041 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0041Mark01]; decide +kernel

theorem checkedPart2Row0041Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0041 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0041 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0041Mark02]; decide +kernel

theorem checkedPart2Row0041Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0041 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0041 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0041Mark03]; decide +kernel

theorem checkedPart2Row0041Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0041 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0041 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0041Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0041 : indexedFinalGate seedPart2Row0041 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0041) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0041Mark00, checkedPart2Row0041Mark01, checkedPart2Row0041Mark02, checkedPart2Row0041Mark03, checkedPart2Row0041Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0041

theorem checkedPart2Row0042Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0042 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0042 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0042Mark00]; decide +kernel

theorem checkedPart2Row0042Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0042 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0042 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0042Mark01]; decide +kernel

theorem checkedPart2Row0042Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0042 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0042 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0042Mark02]; decide +kernel

theorem checkedPart2Row0042Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0042 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0042 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0042Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0042 : indexedFinalGate seedPart2Row0042 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0042) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0042Mark00, checkedPart2Row0042Mark01, checkedPart2Row0042Mark02, checkedPart2Row0042Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0042

theorem checkedPart2Row0043Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0043 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0043 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0043Mark00]; decide +kernel

theorem checkedPart2Row0043Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0043 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0043 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0043Mark01]; decide +kernel

theorem checkedPart2Row0043Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0043 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0043 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0043Mark02]; decide +kernel

theorem checkedPart2Row0043Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0043 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0043 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0043Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0043 : indexedFinalGate seedPart2Row0043 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0043) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0043Mark00, checkedPart2Row0043Mark01, checkedPart2Row0043Mark02, checkedPart2Row0043Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0043

theorem checkedPart2Row0044Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0044 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0044 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0044Mark00]; decide +kernel

theorem checkedPart2Row0044Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0044 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0044 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0044Mark01]; decide +kernel

theorem checkedPart2Row0044Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0044 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0044 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0044Mark02]; decide +kernel

theorem checkedPart2Row0044Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0044 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0044 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0044Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0044 : indexedFinalGate seedPart2Row0044 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0044) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0044Mark00, checkedPart2Row0044Mark01, checkedPart2Row0044Mark02, checkedPart2Row0044Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0044

theorem checkedPart2Row0045Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0045 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0045 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0045Mark00]; decide +kernel

theorem checkedPart2Row0045Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0045 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0045 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0045Mark01]; decide +kernel

theorem checkedPart2Row0045Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0045 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0045 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0045Mark02]; decide +kernel

theorem checkedPart2Row0045Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0045 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0045 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0045Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0045 : indexedFinalGate seedPart2Row0045 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0045) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0045Mark00, checkedPart2Row0045Mark01, checkedPart2Row0045Mark02, checkedPart2Row0045Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0045

theorem checkedPart2Row0046Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0046 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0046 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0046Mark00]; decide +kernel

theorem checkedPart2Row0046Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0046 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0046 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0046Mark01]; decide +kernel

theorem checkedPart2Row0046Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0046 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0046 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0046Mark02]; decide +kernel

theorem checkedPart2Row0046Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0046 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0046 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0046Mark03]; decide +kernel

theorem checkedPart2Row0046Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0046 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0046 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0046Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0046 : indexedFinalGate seedPart2Row0046 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0046) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0046Mark00, checkedPart2Row0046Mark01, checkedPart2Row0046Mark02, checkedPart2Row0046Mark03, checkedPart2Row0046Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0046

theorem checkedPart2Row0047Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0047 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0047 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0047Mark00]; decide +kernel

theorem checkedPart2Row0047Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0047 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0047 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0047Mark01]; decide +kernel

theorem checkedPart2Row0047Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0047 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0047 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0047Mark02]; decide +kernel

theorem checkedPart2Row0047Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0047 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0047 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0047Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0047 : indexedFinalGate seedPart2Row0047 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0047) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0047Mark00, checkedPart2Row0047Mark01, checkedPart2Row0047Mark02, checkedPart2Row0047Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0047

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
