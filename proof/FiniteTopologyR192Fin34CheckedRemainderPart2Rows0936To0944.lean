module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0936To0944
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0936Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0936 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0936 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0936Mark00]; decide +kernel

theorem checkedPart2Row0936Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0936 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0936 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0936Mark01]; decide +kernel

theorem checkedPart2Row0936Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0936 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0936 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0936Mark02]; decide +kernel

theorem checkedPart2Row0936Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0936 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0936 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0936Mark03]; decide +kernel

theorem checkedPart2Row0936Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0936 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0936 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0936Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0936 : indexedFinalGate seedPart2Row0936 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0936) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0936Mark00, checkedPart2Row0936Mark01, checkedPart2Row0936Mark02, checkedPart2Row0936Mark03, checkedPart2Row0936Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0936

theorem checkedPart2Row0937Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0937 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0937 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0937Mark00]; decide +kernel

theorem checkedPart2Row0937Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0937 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0937 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0937Mark01]; decide +kernel

theorem checkedPart2Row0937Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0937 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0937 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0937Mark02]; decide +kernel

theorem checkedPart2Row0937Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0937 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0937 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0937Mark03]; decide +kernel

theorem checkedPart2Row0937Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0937 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0937 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0937Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0937 : indexedFinalGate seedPart2Row0937 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0937) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0937Mark00, checkedPart2Row0937Mark01, checkedPart2Row0937Mark02, checkedPart2Row0937Mark03, checkedPart2Row0937Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0937

theorem checkedPart2Row0938Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0938 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0938 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0938Mark00]; decide +kernel

theorem checkedPart2Row0938Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0938 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0938 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0938Mark01]; decide +kernel

theorem checkedPart2Row0938Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0938 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0938 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0938Mark02]; decide +kernel

theorem checkedPart2Row0938Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0938 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0938 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0938Mark03]; decide +kernel

theorem checkedPart2Row0938Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0938 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0938 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0938Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0938 : indexedFinalGate seedPart2Row0938 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0938) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0938Mark00, checkedPart2Row0938Mark01, checkedPart2Row0938Mark02, checkedPart2Row0938Mark03, checkedPart2Row0938Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0938

theorem checkedPart2Row0939Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0939 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0939 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0939Mark00]; decide +kernel

theorem checkedPart2Row0939Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0939 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0939 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0939Mark01]; decide +kernel

theorem checkedPart2Row0939Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0939 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0939 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0939Mark02]; decide +kernel

theorem checkedPart2Row0939Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0939 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0939 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0939Mark03]; decide +kernel

theorem checkedPart2Row0939Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0939 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0939 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0939Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0939 : indexedFinalGate seedPart2Row0939 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0939) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0939Mark00, checkedPart2Row0939Mark01, checkedPart2Row0939Mark02, checkedPart2Row0939Mark03, checkedPart2Row0939Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0939

theorem checkedPart2Row0940Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0940 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0940 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0940Mark00]; decide +kernel

theorem checkedPart2Row0940Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0940 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0940 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0940Mark01]; decide +kernel

theorem checkedPart2Row0940Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0940 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0940 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0940Mark02]; decide +kernel

theorem checkedPart2Row0940Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0940 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0940 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0940Mark03]; decide +kernel

theorem checkedPart2Row0940Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0940 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0940 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0940Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0940 : indexedFinalGate seedPart2Row0940 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0940) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0940Mark00, checkedPart2Row0940Mark01, checkedPart2Row0940Mark02, checkedPart2Row0940Mark03, checkedPart2Row0940Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0940

theorem checkedPart2Row0941Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0941 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0941 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0941Mark00]; decide +kernel

theorem checkedPart2Row0941Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0941 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0941 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0941Mark01]; decide +kernel

theorem checkedPart2Row0941Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0941 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0941 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0941Mark02]; decide +kernel

theorem checkedPart2Row0941Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0941 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0941 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0941Mark03]; decide +kernel

theorem checkedPart2Row0941Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0941 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0941 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0941Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0941 : indexedFinalGate seedPart2Row0941 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0941) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0941Mark00, checkedPart2Row0941Mark01, checkedPart2Row0941Mark02, checkedPart2Row0941Mark03, checkedPart2Row0941Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0941

theorem checkedPart2Row0942Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0942 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0942 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0942Mark01]; decide +kernel

theorem checkedPart2Row0942Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0942 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0942 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0942Mark02]; decide +kernel

theorem checkedPart2Row0942Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0942 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0942 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0942Mark03]; decide +kernel

theorem checkedPart2Row0942Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0942 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0942 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0942Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0942 : indexedFinalGate seedPart2Row0942 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0942) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0942Mark01, checkedPart2Row0942Mark02, checkedPart2Row0942Mark03, checkedPart2Row0942Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0942

theorem checkedPart2Row0943Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0943 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0943 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0943Mark00]; decide +kernel

theorem checkedPart2Row0943Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0943 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0943 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0943Mark01]; decide +kernel

theorem checkedPart2Row0943Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0943 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0943 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0943Mark02]; decide +kernel

theorem checkedPart2Row0943Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0943 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0943 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0943Mark03]; decide +kernel

theorem checkedPart2Row0943Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0943 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0943 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0943Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0943 : indexedFinalGate seedPart2Row0943 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0943) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0943Mark00, checkedPart2Row0943Mark01, checkedPart2Row0943Mark02, checkedPart2Row0943Mark03, checkedPart2Row0943Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0943

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
