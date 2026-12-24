module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0044To0052
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0044Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0044 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0044 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0044Mark00]; decide +kernel

theorem checkedPart1Row0044Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0044 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0044 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0044Mark01]; decide +kernel

theorem checkedPart1Row0044Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0044 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0044 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0044Mark02]; decide +kernel

theorem checkedPart1Row0044Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0044 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0044 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0044Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0044 : indexedFinalGate seedPart1Row0044 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0044) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0044Mark00, checkedPart1Row0044Mark01, checkedPart1Row0044Mark02, checkedPart1Row0044Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0044

theorem checkedPart1Row0045Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0045 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0045 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0045Mark00]; decide +kernel

theorem checkedPart1Row0045Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0045 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0045 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0045Mark01]; decide +kernel

theorem checkedPart1Row0045Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0045 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0045 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0045Mark02]; decide +kernel

theorem checkedPart1Row0045Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0045 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0045 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0045Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0045 : indexedFinalGate seedPart1Row0045 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0045) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0045Mark00, checkedPart1Row0045Mark01, checkedPart1Row0045Mark02, checkedPart1Row0045Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0045

theorem checkedPart1Row0046Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0046 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0046 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0046Mark00]; decide +kernel

theorem checkedPart1Row0046Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0046 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0046 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0046Mark01]; decide +kernel

theorem checkedPart1Row0046Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0046 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0046 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0046Mark02]; decide +kernel

theorem checkedPart1Row0046Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0046 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0046 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0046Mark03]; decide +kernel

theorem checkedPart1Row0046Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0046 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0046 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0046Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0046 : indexedFinalGate seedPart1Row0046 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0046) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0046Mark00, checkedPart1Row0046Mark01, checkedPart1Row0046Mark02, checkedPart1Row0046Mark03, checkedPart1Row0046Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0046

theorem checkedPart1Row0047Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0047 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0047 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0047Mark00]; decide +kernel

theorem checkedPart1Row0047Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0047 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0047 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0047Mark01]; decide +kernel

theorem checkedPart1Row0047Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0047 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0047 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0047Mark02]; decide +kernel

theorem checkedPart1Row0047Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0047 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0047 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0047Mark03]; decide +kernel

theorem checkedPart1Row0047Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0047 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0047 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0047Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0047 : indexedFinalGate seedPart1Row0047 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0047) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0047Mark00, checkedPart1Row0047Mark01, checkedPart1Row0047Mark02, checkedPart1Row0047Mark03, checkedPart1Row0047Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0047

theorem checkedPart1Row0048Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0048 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0048 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0048Mark00]; decide +kernel

theorem checkedPart1Row0048Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0048 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0048 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0048Mark01]; decide +kernel

theorem checkedPart1Row0048Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0048 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0048 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0048Mark02]; decide +kernel

theorem checkedPart1Row0048Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0048 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0048 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0048Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0048 : indexedFinalGate seedPart1Row0048 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0048) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0048Mark00, checkedPart1Row0048Mark01, checkedPart1Row0048Mark02, checkedPart1Row0048Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0048

theorem checkedPart1Row0049Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0049 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0049 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0049Mark00]; decide +kernel

theorem checkedPart1Row0049Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0049 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0049 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0049Mark01]; decide +kernel

theorem checkedPart1Row0049Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0049 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0049 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0049Mark02]; decide +kernel

theorem checkedPart1Row0049Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0049 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0049 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0049Mark03]; decide +kernel

theorem checkedPart1Row0049Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0049 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0049 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0049Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0049 : indexedFinalGate seedPart1Row0049 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0049) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0049Mark00, checkedPart1Row0049Mark01, checkedPart1Row0049Mark02, checkedPart1Row0049Mark03, checkedPart1Row0049Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0049

theorem checkedPart1Row0050Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0050 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0050 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0050Mark00]; decide +kernel

theorem checkedPart1Row0050Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0050 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0050 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0050Mark01]; decide +kernel

theorem checkedPart1Row0050Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0050 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0050 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0050Mark02]; decide +kernel

theorem checkedPart1Row0050Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0050 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0050 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0050Mark03]; decide +kernel

theorem checkedPart1Row0050Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0050 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0050 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0050Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0050 : indexedFinalGate seedPart1Row0050 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0050) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0050Mark00, checkedPart1Row0050Mark01, checkedPart1Row0050Mark02, checkedPart1Row0050Mark03, checkedPart1Row0050Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0050

theorem checkedPart1Row0051Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0051 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0051 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0051Mark00]; decide +kernel

theorem checkedPart1Row0051Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0051 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0051 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0051Mark01]; decide +kernel

theorem checkedPart1Row0051Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0051 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0051 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0051Mark02]; decide +kernel

theorem checkedPart1Row0051Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0051 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0051 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0051Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0051 : indexedFinalGate seedPart1Row0051 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0051) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0051Mark00, checkedPart1Row0051Mark01, checkedPart1Row0051Mark02, checkedPart1Row0051Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0051

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
