module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0960To0968
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0960Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0960 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0960 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0960Mark00]; decide +kernel

theorem checkedPart2Row0960Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0960 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0960 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0960Mark01]; decide +kernel

theorem checkedPart2Row0960Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0960 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0960 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0960Mark02]; decide +kernel

theorem checkedPart2Row0960Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0960 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0960 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0960Mark03]; decide +kernel

theorem checkedPart2Row0960Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0960 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0960 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0960Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0960 : indexedFinalGate seedPart2Row0960 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0960) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0960Mark00, checkedPart2Row0960Mark01, checkedPart2Row0960Mark02, checkedPart2Row0960Mark03, checkedPart2Row0960Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0960

theorem checkedPart2Row0961Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0961 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0961 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0961Mark00]; decide +kernel

theorem checkedPart2Row0961Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0961 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0961 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0961Mark01]; decide +kernel

theorem checkedPart2Row0961Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0961 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0961 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0961Mark02]; decide +kernel

theorem checkedPart2Row0961Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0961 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0961 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0961Mark03]; decide +kernel

theorem checkedPart2Row0961Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0961 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0961 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0961Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0961 : indexedFinalGate seedPart2Row0961 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0961) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0961Mark00, checkedPart2Row0961Mark01, checkedPart2Row0961Mark02, checkedPart2Row0961Mark03, checkedPart2Row0961Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0961

theorem checkedPart2Row0962Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0962 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0962 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0962Mark00]; decide +kernel

theorem checkedPart2Row0962Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0962 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0962 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0962Mark01]; decide +kernel

theorem checkedPart2Row0962Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0962 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0962 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0962Mark02]; decide +kernel

theorem checkedPart2Row0962Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0962 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0962 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0962Mark03]; decide +kernel

theorem checkedPart2Row0962Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0962 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0962 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0962Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0962 : indexedFinalGate seedPart2Row0962 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0962) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0962Mark00, checkedPart2Row0962Mark01, checkedPart2Row0962Mark02, checkedPart2Row0962Mark03, checkedPart2Row0962Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0962

theorem checkedPart2Row0963Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0963 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0963 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0963Mark00]; decide +kernel

theorem checkedPart2Row0963Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0963 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0963 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0963Mark01]; decide +kernel

theorem checkedPart2Row0963Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0963 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0963 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0963Mark02]; decide +kernel

theorem checkedPart2Row0963Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0963 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0963 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0963Mark03]; decide +kernel

theorem checkedPart2Row0963Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0963 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0963 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0963Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0963 : indexedFinalGate seedPart2Row0963 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0963) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0963Mark00, checkedPart2Row0963Mark01, checkedPart2Row0963Mark02, checkedPart2Row0963Mark03, checkedPart2Row0963Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0963

theorem checkedPart2Row0964Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0964 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0964 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0964Mark00]; decide +kernel

theorem checkedPart2Row0964Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0964 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0964 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0964Mark01]; decide +kernel

theorem checkedPart2Row0964Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0964 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0964 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0964Mark02]; decide +kernel

theorem checkedPart2Row0964Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0964 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0964 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0964Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0964 : indexedFinalGate seedPart2Row0964 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0964) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0964Mark00, checkedPart2Row0964Mark01, checkedPart2Row0964Mark02, checkedPart2Row0964Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0964

theorem checkedPart2Row0965Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0965 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0965 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0965Mark00]; decide +kernel

theorem checkedPart2Row0965Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0965 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0965 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0965Mark01]; decide +kernel

theorem checkedPart2Row0965Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0965 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0965 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0965Mark02]; decide +kernel

theorem checkedPart2Row0965Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0965 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0965 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0965Mark03]; decide +kernel

theorem checkedPart2Row0965Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0965 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0965 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0965Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0965 : indexedFinalGate seedPart2Row0965 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0965) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0965Mark00, checkedPart2Row0965Mark01, checkedPart2Row0965Mark02, checkedPart2Row0965Mark03, checkedPart2Row0965Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0965

theorem checkedPart2Row0966Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0966 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0966 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0966Mark00]; decide +kernel

theorem checkedPart2Row0966Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0966 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0966 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0966Mark01]; decide +kernel

theorem checkedPart2Row0966Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0966 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0966 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0966Mark02]; decide +kernel

theorem checkedPart2Row0966Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0966 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0966 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0966Mark03]; decide +kernel

theorem checkedPart2Row0966Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0966 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0966 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0966Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0966 : indexedFinalGate seedPart2Row0966 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0966) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0966Mark00, checkedPart2Row0966Mark01, checkedPart2Row0966Mark02, checkedPart2Row0966Mark03, checkedPart2Row0966Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0966

theorem checkedPart2Row0967Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0967 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0967 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0967Mark00]; decide +kernel

theorem checkedPart2Row0967Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0967 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0967 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0967Mark01]; decide +kernel

theorem checkedPart2Row0967Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0967 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0967 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0967Mark02]; decide +kernel

theorem checkedPart2Row0967Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0967 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0967 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0967Mark03]; decide +kernel

theorem checkedPart2Row0967Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0967 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0967 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0967Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0967 : indexedFinalGate seedPart2Row0967 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0967) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0967Mark00, checkedPart2Row0967Mark01, checkedPart2Row0967Mark02, checkedPart2Row0967Mark03, checkedPart2Row0967Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0967

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
