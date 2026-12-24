module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0952To0960
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0952Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0952 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0952 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0952Mark00]; decide +kernel

theorem checkedPart2Row0952Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0952 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0952 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0952Mark01]; decide +kernel

theorem checkedPart2Row0952Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0952 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0952 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0952Mark02]; decide +kernel

theorem checkedPart2Row0952Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0952 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0952 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0952Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0952 : indexedFinalGate seedPart2Row0952 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0952) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0952Mark00, checkedPart2Row0952Mark01, checkedPart2Row0952Mark02, checkedPart2Row0952Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0952

theorem checkedPart2Row0953Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0953 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0953 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0953Mark00]; decide +kernel

theorem checkedPart2Row0953Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0953 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0953 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0953Mark01]; decide +kernel

theorem checkedPart2Row0953Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0953 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0953 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0953Mark02]; decide +kernel

theorem checkedPart2Row0953Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0953 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0953 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0953Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0953 : indexedFinalGate seedPart2Row0953 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0953) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0953Mark00, checkedPart2Row0953Mark01, checkedPart2Row0953Mark02, checkedPart2Row0953Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0953

theorem checkedPart2Row0954Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0954 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0954 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0954Mark00]; decide +kernel

theorem checkedPart2Row0954Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0954 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0954 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0954Mark01]; decide +kernel

theorem checkedPart2Row0954Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0954 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0954 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0954Mark02]; decide +kernel

theorem checkedPart2Row0954Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0954 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0954 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0954Mark03]; decide +kernel

theorem checkedPart2Row0954Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0954 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0954 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0954Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0954 : indexedFinalGate seedPart2Row0954 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0954) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0954Mark00, checkedPart2Row0954Mark01, checkedPart2Row0954Mark02, checkedPart2Row0954Mark03, checkedPart2Row0954Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0954

theorem checkedPart2Row0955Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0955 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0955 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0955Mark00]; decide +kernel

theorem checkedPart2Row0955Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0955 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0955 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0955Mark01]; decide +kernel

theorem checkedPart2Row0955Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0955 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0955 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0955Mark02]; decide +kernel

theorem checkedPart2Row0955Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0955 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0955 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0955Mark03]; decide +kernel

theorem checkedPart2Row0955Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0955 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0955 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0955Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0955 : indexedFinalGate seedPart2Row0955 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0955) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0955Mark00, checkedPart2Row0955Mark01, checkedPart2Row0955Mark02, checkedPart2Row0955Mark03, checkedPart2Row0955Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0955

theorem checkedPart2Row0956Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0956 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0956 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0956Mark00]; decide +kernel

theorem checkedPart2Row0956Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0956 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0956 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0956Mark01]; decide +kernel

theorem checkedPart2Row0956Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0956 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0956 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0956Mark02]; decide +kernel

theorem checkedPart2Row0956Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0956 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0956 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0956Mark03]; decide +kernel

theorem checkedPart2Row0956Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0956 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0956 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0956Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0956 : indexedFinalGate seedPart2Row0956 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0956) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0956Mark00, checkedPart2Row0956Mark01, checkedPart2Row0956Mark02, checkedPart2Row0956Mark03, checkedPart2Row0956Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0956

theorem checkedPart2Row0957Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0957 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0957 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0957Mark00]; decide +kernel

theorem checkedPart2Row0957Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0957 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0957 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0957Mark01]; decide +kernel

theorem checkedPart2Row0957Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0957 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0957 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0957Mark02]; decide +kernel

theorem checkedPart2Row0957Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0957 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0957 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0957Mark03]; decide +kernel

theorem checkedPart2Row0957Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0957 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0957 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0957Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0957 : indexedFinalGate seedPart2Row0957 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0957) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0957Mark00, checkedPart2Row0957Mark01, checkedPart2Row0957Mark02, checkedPart2Row0957Mark03, checkedPart2Row0957Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0957

theorem checkedPart2Row0958Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0958 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0958 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0958Mark00]; decide +kernel

theorem checkedPart2Row0958Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0958 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0958 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0958Mark01]; decide +kernel

theorem checkedPart2Row0958Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0958 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0958 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0958Mark02]; decide +kernel

theorem checkedPart2Row0958Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0958 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0958 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0958Mark03]; decide +kernel

theorem checkedPart2Row0958Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0958 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0958 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0958Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0958 : indexedFinalGate seedPart2Row0958 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0958) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0958Mark00, checkedPart2Row0958Mark01, checkedPart2Row0958Mark02, checkedPart2Row0958Mark03, checkedPart2Row0958Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0958

theorem checkedPart2Row0959Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0959 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0959 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0959Mark00]; decide +kernel

theorem checkedPart2Row0959Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0959 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0959 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0959Mark01]; decide +kernel

theorem checkedPart2Row0959Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0959 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0959 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0959Mark02]; decide +kernel

theorem checkedPart2Row0959Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0959 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0959 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0959Mark03]; decide +kernel

theorem checkedPart2Row0959Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0959 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0959 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0959Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0959 : indexedFinalGate seedPart2Row0959 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0959) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0959Mark00, checkedPart2Row0959Mark01, checkedPart2Row0959Mark02, checkedPart2Row0959Mark03, checkedPart2Row0959Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0959

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
