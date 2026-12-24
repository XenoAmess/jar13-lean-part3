module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0992To1000
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0992Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0992 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0992 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0992Mark00]; decide +kernel

theorem checkedPart2Row0992Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0992 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0992 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0992Mark01]; decide +kernel

theorem checkedPart2Row0992Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0992 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0992 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0992Mark02]; decide +kernel

theorem checkedPart2Row0992Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0992 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0992 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0992Mark03]; decide +kernel

theorem checkedPart2Row0992Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0992 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0992 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0992Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0992 : indexedFinalGate seedPart2Row0992 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0992) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0992Mark00, checkedPart2Row0992Mark01, checkedPart2Row0992Mark02, checkedPart2Row0992Mark03, checkedPart2Row0992Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0992

theorem checkedPart2Row0993Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0993 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0993 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0993Mark01]; decide +kernel

theorem checkedPart2Row0993Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0993 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0993 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0993Mark02]; decide +kernel

theorem checkedPart2Row0993Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0993 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0993 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0993Mark03]; decide +kernel

theorem checkedPart2Row0993Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0993 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0993 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0993Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0993 : indexedFinalGate seedPart2Row0993 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0993) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0993Mark01, checkedPart2Row0993Mark02, checkedPart2Row0993Mark03, checkedPart2Row0993Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0993

theorem checkedPart2Row0994Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0994 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0994 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0994Mark00]; decide +kernel

theorem checkedPart2Row0994Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0994 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0994 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0994Mark01]; decide +kernel

theorem checkedPart2Row0994Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0994 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0994 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0994Mark02]; decide +kernel

theorem checkedPart2Row0994Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0994 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0994 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0994Mark03]; decide +kernel

theorem checkedPart2Row0994Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0994 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0994 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0994Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0994 : indexedFinalGate seedPart2Row0994 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0994) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0994Mark00, checkedPart2Row0994Mark01, checkedPart2Row0994Mark02, checkedPart2Row0994Mark03, checkedPart2Row0994Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0994

theorem checkedPart2Row0995Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0995 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0995 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0995Mark00]; decide +kernel

theorem checkedPart2Row0995Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0995 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0995 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0995Mark01]; decide +kernel

theorem checkedPart2Row0995Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0995 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0995 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0995Mark02]; decide +kernel

theorem checkedPart2Row0995Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0995 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0995 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0995Mark03]; decide +kernel

theorem checkedPart2Row0995Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0995 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0995 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0995Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0995 : indexedFinalGate seedPart2Row0995 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0995) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0995Mark00, checkedPart2Row0995Mark01, checkedPart2Row0995Mark02, checkedPart2Row0995Mark03, checkedPart2Row0995Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0995

theorem checkedPart2Row0996Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0996 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0996 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0996Mark00]; decide +kernel

theorem checkedPart2Row0996Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0996 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0996 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0996Mark01]; decide +kernel

theorem checkedPart2Row0996Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0996 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0996 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0996Mark02]; decide +kernel

theorem checkedPart2Row0996Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0996 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0996 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0996Mark03]; decide +kernel

theorem checkedPart2Row0996Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0996 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0996 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0996Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0996 : indexedFinalGate seedPart2Row0996 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0996) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0996Mark00, checkedPart2Row0996Mark01, checkedPart2Row0996Mark02, checkedPart2Row0996Mark03, checkedPart2Row0996Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0996

theorem checkedPart2Row0997Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0997 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0997 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0997Mark00]; decide +kernel

theorem checkedPart2Row0997Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0997 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0997 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0997Mark01]; decide +kernel

theorem checkedPart2Row0997Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0997 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0997 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0997Mark02]; decide +kernel

theorem checkedPart2Row0997Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0997 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0997 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0997Mark03]; decide +kernel

theorem checkedPart2Row0997Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0997 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0997 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0997Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0997 : indexedFinalGate seedPart2Row0997 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0997) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0997Mark00, checkedPart2Row0997Mark01, checkedPart2Row0997Mark02, checkedPart2Row0997Mark03, checkedPart2Row0997Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0997

theorem checkedPart2Row0998Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0998 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0998 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0998Mark00]; decide +kernel

theorem checkedPart2Row0998Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0998 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0998 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0998Mark01]; decide +kernel

theorem checkedPart2Row0998Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0998 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0998 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0998Mark02]; decide +kernel

theorem checkedPart2Row0998Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0998 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0998 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0998Mark03]; decide +kernel

theorem checkedPart2Row0998Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0998 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0998 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0998Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0998 : indexedFinalGate seedPart2Row0998 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0998) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0998Mark00, checkedPart2Row0998Mark01, checkedPart2Row0998Mark02, checkedPart2Row0998Mark03, checkedPart2Row0998Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0998

theorem checkedPart2Row0999Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0999 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0999 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0999Mark00]; decide +kernel

theorem checkedPart2Row0999Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0999 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0999 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0999Mark01]; decide +kernel

theorem checkedPart2Row0999Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0999 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0999 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0999Mark02]; decide +kernel

theorem checkedPart2Row0999Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0999 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0999 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0999Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0999 : indexedFinalGate seedPart2Row0999 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0999) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0999Mark00, checkedPart2Row0999Mark01, checkedPart2Row0999Mark02, checkedPart2Row0999Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0999

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
