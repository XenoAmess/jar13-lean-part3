module

public import FiniteTopologyThirteenSingle327Residual1937To1945Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1937Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1937 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1937 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1937Mark00]
  decide +kernel

theorem checkedPart2Row1937Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1937 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1937 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1937Mark01]
  decide +kernel

theorem checkedPart2Row1937Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1937 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1937 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1937Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1937 : indexedFinalGate seedPart2Row1937 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1937) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1937Mark00, checkedPart2Row1937Mark01, checkedPart2Row1937Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1937

theorem checkedPart2Row1938Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1938 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1938 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1938Mark00]
  decide +kernel

theorem checkedPart2Row1938Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1938 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1938 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1938Mark01]
  decide +kernel

theorem checkedPart2Row1938Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1938 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1938 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1938Mark02]
  decide +kernel

theorem checkedPart2Row1938Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1938 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1938 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1938Mark03]
  decide +kernel

theorem checkedPart2Row1938Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1938 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1938 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1938Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1938 : indexedFinalGate seedPart2Row1938 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1938) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1938Mark00, checkedPart2Row1938Mark01, checkedPart2Row1938Mark02, checkedPart2Row1938Mark03, checkedPart2Row1938Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1938

theorem checkedPart2Row1939Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1939 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1939 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1939Mark00]
  decide +kernel

theorem checkedPart2Row1939Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1939 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1939 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1939Mark01]
  decide +kernel

theorem checkedPart2Row1939Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1939 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1939 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1939Mark02]
  decide +kernel

theorem checkedPart2Row1939Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1939 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1939 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1939Mark03]
  decide +kernel

theorem checkedPart2Row1939Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1939 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1939 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1939Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1939 : indexedFinalGate seedPart2Row1939 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1939) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1939Mark00, checkedPart2Row1939Mark01, checkedPart2Row1939Mark02, checkedPart2Row1939Mark03, checkedPart2Row1939Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1939

theorem checkedPart2Row1940Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1940 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1940 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1940Mark00]
  decide +kernel

theorem checkedPart2Row1940Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1940 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1940 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1940Mark01]
  decide +kernel

theorem checkedPart2Row1940Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1940 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1940 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1940Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1940 : indexedFinalGate seedPart2Row1940 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1940) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1940Mark00, checkedPart2Row1940Mark01, checkedPart2Row1940Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1940

theorem checkedPart2Row1941Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1941 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1941 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1941Mark00]
  decide +kernel

theorem checkedPart2Row1941Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1941 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1941 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1941Mark01]
  decide +kernel

theorem checkedPart2Row1941Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1941 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1941 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1941Mark02]
  decide +kernel

theorem checkedPart2Row1941Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1941 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1941 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1941Mark03]
  decide +kernel

theorem checkedPart2Row1941Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1941 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1941 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1941Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1941 : indexedFinalGate seedPart2Row1941 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1941) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1941Mark00, checkedPart2Row1941Mark01, checkedPart2Row1941Mark02, checkedPart2Row1941Mark03, checkedPart2Row1941Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1941

theorem checkedPart2Row1942Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1942 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1942 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1942Mark00]
  decide +kernel

theorem checkedPart2Row1942Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1942 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1942 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1942Mark01]
  decide +kernel

theorem checkedPart2Row1942Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1942 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1942 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1942Mark02]
  decide +kernel

theorem checkedPart2Row1942Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1942 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1942 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1942Mark03]
  decide +kernel

theorem checkedPart2Row1942Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1942 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1942 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1942Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1942 : indexedFinalGate seedPart2Row1942 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1942) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1942Mark00, checkedPart2Row1942Mark01, checkedPart2Row1942Mark02, checkedPart2Row1942Mark03, checkedPart2Row1942Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1942

theorem checkedPart2Row1943Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1943 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1943 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1943Mark00]
  decide +kernel

theorem checkedPart2Row1943Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1943 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1943 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1943Mark01]
  decide +kernel

theorem checkedPart2Row1943Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1943 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1943 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1943Mark02]
  decide +kernel

theorem checkedPart2Row1943Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1943 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1943 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1943Mark03]
  decide +kernel

theorem checkedPart2Row1943Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1943 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1943 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1943Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1943 : indexedFinalGate seedPart2Row1943 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1943) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1943Mark00, checkedPart2Row1943Mark01, checkedPart2Row1943Mark02, checkedPart2Row1943Mark03, checkedPart2Row1943Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1943

theorem checkedPart2Row1944Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1944 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1944 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1944Mark00]
  decide +kernel

theorem checkedPart2Row1944Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1944 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1944 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1944Mark01]
  decide +kernel

theorem checkedPart2Row1944Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1944 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1944 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1944Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1944 : indexedFinalGate seedPart2Row1944 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1944) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1944Mark00, checkedPart2Row1944Mark01, checkedPart2Row1944Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1944

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
