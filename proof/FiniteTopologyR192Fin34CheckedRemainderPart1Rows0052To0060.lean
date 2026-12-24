module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0052To0060
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0052Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0052 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0052 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0052Mark00]; decide +kernel

theorem checkedPart1Row0052Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0052 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0052 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0052Mark01]; decide +kernel

theorem checkedPart1Row0052Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0052 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0052 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0052Mark02]; decide +kernel

theorem checkedPart1Row0052Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0052 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0052 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0052Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0052 : indexedFinalGate seedPart1Row0052 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0052) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0052Mark00, checkedPart1Row0052Mark01, checkedPart1Row0052Mark02, checkedPart1Row0052Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0052

theorem checkedPart1Row0053Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0053 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0053 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0053Mark00]; decide +kernel

theorem checkedPart1Row0053Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0053 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0053 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0053Mark01]; decide +kernel

theorem checkedPart1Row0053Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0053 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0053 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0053Mark02]; decide +kernel

theorem checkedPart1Row0053Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0053 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0053 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0053Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0053 : indexedFinalGate seedPart1Row0053 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0053) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0053Mark00, checkedPart1Row0053Mark01, checkedPart1Row0053Mark02, checkedPart1Row0053Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0053

theorem checkedPart1Row0054Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0054 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0054 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0054Mark00]; decide +kernel

theorem checkedPart1Row0054Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0054 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0054 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0054Mark01]; decide +kernel

theorem checkedPart1Row0054Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0054 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0054 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0054Mark02]; decide +kernel

theorem checkedPart1Row0054Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0054 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0054 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0054Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0054 : indexedFinalGate seedPart1Row0054 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0054) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0054Mark00, checkedPart1Row0054Mark01, checkedPart1Row0054Mark02, checkedPart1Row0054Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0054

theorem checkedPart1Row0055Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0055 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0055 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0055Mark00]; decide +kernel

theorem checkedPart1Row0055Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0055 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0055 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0055Mark01]; decide +kernel

theorem checkedPart1Row0055Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0055 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0055 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0055Mark02]; decide +kernel

theorem checkedPart1Row0055Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0055 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0055 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0055Mark03]; decide +kernel

theorem checkedPart1Row0055Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0055 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0055 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0055Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0055 : indexedFinalGate seedPart1Row0055 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0055) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0055Mark00, checkedPart1Row0055Mark01, checkedPart1Row0055Mark02, checkedPart1Row0055Mark03, checkedPart1Row0055Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0055

theorem checkedPart1Row0056Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0056 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0056 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0056Mark00]; decide +kernel

theorem checkedPart1Row0056Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0056 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0056 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0056Mark01]; decide +kernel

theorem checkedPart1Row0056Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0056 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0056 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0056Mark02]; decide +kernel

theorem checkedPart1Row0056Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0056 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0056 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0056Mark03]; decide +kernel

theorem checkedPart1Row0056Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0056 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0056 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0056Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0056 : indexedFinalGate seedPart1Row0056 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0056) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0056Mark00, checkedPart1Row0056Mark01, checkedPart1Row0056Mark02, checkedPart1Row0056Mark03, checkedPart1Row0056Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0056

theorem checkedPart1Row0057Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0057 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0057 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0057Mark00]; decide +kernel

theorem checkedPart1Row0057Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0057 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0057 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0057Mark01]; decide +kernel

theorem checkedPart1Row0057Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0057 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0057 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0057Mark02]; decide +kernel

theorem checkedPart1Row0057Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0057 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0057 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0057Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0057 : indexedFinalGate seedPart1Row0057 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0057) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0057Mark00, checkedPart1Row0057Mark01, checkedPart1Row0057Mark02, checkedPart1Row0057Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0057

theorem checkedPart1Row0058Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0058 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0058 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0058Mark00]; decide +kernel

theorem checkedPart1Row0058Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0058 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0058 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0058Mark01]; decide +kernel

theorem checkedPart1Row0058Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0058 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0058 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0058Mark02]; decide +kernel

theorem checkedPart1Row0058Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0058 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0058 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0058Mark03]; decide +kernel

theorem checkedPart1Row0058Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0058 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0058 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0058Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0058 : indexedFinalGate seedPart1Row0058 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0058) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0058Mark00, checkedPart1Row0058Mark01, checkedPart1Row0058Mark02, checkedPart1Row0058Mark03, checkedPart1Row0058Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0058

theorem checkedPart1Row0059Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0059 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0059 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0059Mark00]; decide +kernel

theorem checkedPart1Row0059Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0059 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0059 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0059Mark01]; decide +kernel

theorem checkedPart1Row0059Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0059 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0059 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0059Mark02]; decide +kernel

theorem checkedPart1Row0059Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0059 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0059 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0059Mark03]; decide +kernel

theorem checkedPart1Row0059Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0059 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0059 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0059Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0059 : indexedFinalGate seedPart1Row0059 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0059) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0059Mark00, checkedPart1Row0059Mark01, checkedPart1Row0059Mark02, checkedPart1Row0059Mark03, checkedPart1Row0059Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0059

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
