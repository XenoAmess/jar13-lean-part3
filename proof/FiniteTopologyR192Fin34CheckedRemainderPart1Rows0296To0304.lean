module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0296To0304
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0296Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0296 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0296 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0296Mark00]; decide +kernel

theorem checkedPart1Row0296Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0296 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0296 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0296Mark01]; decide +kernel

theorem checkedPart1Row0296Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0296 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0296 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0296Mark02]; decide +kernel

theorem checkedPart1Row0296Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0296 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0296 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0296Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0296 : indexedFinalGate seedPart1Row0296 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0296) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0296Mark00, checkedPart1Row0296Mark01, checkedPart1Row0296Mark02, checkedPart1Row0296Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0296

theorem checkedPart1Row0297Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0297 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0297 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0297Mark00]; decide +kernel

theorem checkedPart1Row0297Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0297 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0297 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0297Mark01]; decide +kernel

theorem checkedPart1Row0297Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0297 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0297 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0297Mark02]; decide +kernel

theorem checkedPart1Row0297Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0297 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0297 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0297Mark03]; decide +kernel

theorem checkedPart1Row0297Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0297 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0297 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0297Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0297 : indexedFinalGate seedPart1Row0297 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0297) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0297Mark00, checkedPart1Row0297Mark01, checkedPart1Row0297Mark02, checkedPart1Row0297Mark03, checkedPart1Row0297Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0297

theorem checkedPart1Row0298Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0298 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0298 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0298Mark00]; decide +kernel

theorem checkedPart1Row0298Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0298 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0298 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0298Mark01]; decide +kernel

theorem checkedPart1Row0298Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0298 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0298 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0298Mark02]; decide +kernel

theorem checkedPart1Row0298Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0298 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0298 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0298Mark03]; decide +kernel

theorem checkedPart1Row0298Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0298 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0298 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0298Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0298 : indexedFinalGate seedPart1Row0298 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0298) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0298Mark00, checkedPart1Row0298Mark01, checkedPart1Row0298Mark02, checkedPart1Row0298Mark03, checkedPart1Row0298Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0298

theorem checkedPart1Row0299Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0299 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0299 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0299Mark00]; decide +kernel

theorem checkedPart1Row0299Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0299 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0299 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0299Mark01]; decide +kernel

theorem checkedPart1Row0299Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0299 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0299 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0299Mark02]; decide +kernel

theorem checkedPart1Row0299Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0299 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0299 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0299Mark03]; decide +kernel

theorem checkedPart1Row0299Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0299 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0299 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0299Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0299 : indexedFinalGate seedPart1Row0299 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0299) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0299Mark00, checkedPart1Row0299Mark01, checkedPart1Row0299Mark02, checkedPart1Row0299Mark03, checkedPart1Row0299Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0299

theorem checkedPart1Row0300Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0300 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0300 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0300Mark00]; decide +kernel

theorem checkedPart1Row0300Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0300 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0300 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0300Mark01]; decide +kernel

theorem checkedPart1Row0300Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0300 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0300 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0300Mark02]; decide +kernel

theorem checkedPart1Row0300Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0300 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0300 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0300Mark03]; decide +kernel

theorem checkedPart1Row0300Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0300 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0300 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0300Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0300 : indexedFinalGate seedPart1Row0300 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0300) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0300Mark00, checkedPart1Row0300Mark01, checkedPart1Row0300Mark02, checkedPart1Row0300Mark03, checkedPart1Row0300Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0300

theorem checkedPart1Row0301Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0301 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0301 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0301Mark00]; decide +kernel

theorem checkedPart1Row0301Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0301 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0301 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0301Mark01]; decide +kernel

theorem checkedPart1Row0301Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0301 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0301 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0301Mark02]; decide +kernel

theorem checkedPart1Row0301Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0301 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0301 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0301Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0301 : indexedFinalGate seedPart1Row0301 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0301) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0301Mark00, checkedPart1Row0301Mark01, checkedPart1Row0301Mark02, checkedPart1Row0301Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0301

theorem checkedPart1Row0302Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0302 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0302 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0302Mark00]; decide +kernel

theorem checkedPart1Row0302Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0302 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0302 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0302Mark01]; decide +kernel

theorem checkedPart1Row0302Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0302 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0302 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0302Mark02]; decide +kernel

theorem checkedPart1Row0302Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0302 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0302 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0302Mark03]; decide +kernel

theorem checkedPart1Row0302Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0302 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0302 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0302Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0302 : indexedFinalGate seedPart1Row0302 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0302) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0302Mark00, checkedPart1Row0302Mark01, checkedPart1Row0302Mark02, checkedPart1Row0302Mark03, checkedPart1Row0302Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0302

theorem checkedPart1Row0303Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0303 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0303 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0303Mark00]; decide +kernel

theorem checkedPart1Row0303Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0303 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0303 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0303Mark01]; decide +kernel

theorem checkedPart1Row0303Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0303 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0303 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0303Mark02]; decide +kernel

theorem checkedPart1Row0303Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0303 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0303 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0303Mark03]; decide +kernel

theorem checkedPart1Row0303Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0303 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0303 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0303Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0303 : indexedFinalGate seedPart1Row0303 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0303) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0303Mark00, checkedPart1Row0303Mark01, checkedPart1Row0303Mark02, checkedPart1Row0303Mark03, checkedPart1Row0303Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0303

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
