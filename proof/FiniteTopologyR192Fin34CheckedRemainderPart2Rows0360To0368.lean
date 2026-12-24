module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0360To0368
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0360Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0360 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0360 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0360Mark00]; decide +kernel

theorem checkedPart2Row0360Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0360 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0360 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0360Mark01]; decide +kernel

theorem checkedPart2Row0360Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0360 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0360 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0360Mark02]; decide +kernel

theorem checkedPart2Row0360Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0360 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0360 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0360Mark03]; decide +kernel

theorem checkedPart2Row0360Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0360 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0360 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0360Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0360 : indexedFinalGate seedPart2Row0360 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0360) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0360Mark00, checkedPart2Row0360Mark01, checkedPart2Row0360Mark02, checkedPart2Row0360Mark03, checkedPart2Row0360Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0360

theorem checkedPart2Row0361Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0361 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0361 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0361Mark00]; decide +kernel

theorem checkedPart2Row0361Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0361 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0361 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0361Mark01]; decide +kernel

theorem checkedPart2Row0361Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0361 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0361 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0361Mark02]; decide +kernel

theorem checkedPart2Row0361Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0361 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0361 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0361Mark03]; decide +kernel

theorem checkedPart2Row0361Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0361 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0361 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0361Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0361 : indexedFinalGate seedPart2Row0361 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0361) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0361Mark00, checkedPart2Row0361Mark01, checkedPart2Row0361Mark02, checkedPart2Row0361Mark03, checkedPart2Row0361Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0361

theorem checkedPart2Row0362Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0362 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0362 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0362Mark00]; decide +kernel

theorem checkedPart2Row0362Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0362 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0362 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0362Mark01]; decide +kernel

theorem checkedPart2Row0362Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0362 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0362 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0362Mark02]; decide +kernel

theorem checkedPart2Row0362Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0362 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0362 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0362Mark03]; decide +kernel

theorem checkedPart2Row0362Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0362 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0362 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0362Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0362 : indexedFinalGate seedPart2Row0362 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0362) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0362Mark00, checkedPart2Row0362Mark01, checkedPart2Row0362Mark02, checkedPart2Row0362Mark03, checkedPart2Row0362Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0362

theorem checkedPart2Row0363Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0363 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0363 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0363Mark00]; decide +kernel

theorem checkedPart2Row0363Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0363 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0363 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0363Mark01]; decide +kernel

theorem checkedPart2Row0363Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0363 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0363 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0363Mark02]; decide +kernel

theorem checkedPart2Row0363Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0363 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0363 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0363Mark03]; decide +kernel

theorem checkedPart2Row0363Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0363 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0363 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0363Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0363 : indexedFinalGate seedPart2Row0363 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0363) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0363Mark00, checkedPart2Row0363Mark01, checkedPart2Row0363Mark02, checkedPart2Row0363Mark03, checkedPart2Row0363Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0363

theorem checkedPart2Row0364Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0364 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0364 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0364Mark00]; decide +kernel

theorem checkedPart2Row0364Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0364 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0364 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0364Mark01]; decide +kernel

theorem checkedPart2Row0364Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0364 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0364 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0364Mark02]; decide +kernel

theorem checkedPart2Row0364Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0364 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0364 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0364Mark03]; decide +kernel

theorem checkedPart2Row0364Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0364 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0364 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0364Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0364 : indexedFinalGate seedPart2Row0364 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0364) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0364Mark00, checkedPart2Row0364Mark01, checkedPart2Row0364Mark02, checkedPart2Row0364Mark03, checkedPart2Row0364Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0364

theorem checkedPart2Row0365Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0365 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0365 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0365Mark00]; decide +kernel

theorem checkedPart2Row0365Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0365 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0365 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0365Mark01]; decide +kernel

theorem checkedPart2Row0365Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0365 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0365 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0365Mark02]; decide +kernel

theorem checkedPart2Row0365Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0365 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0365 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0365Mark03]; decide +kernel

theorem checkedPart2Row0365Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0365 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0365 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0365Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0365 : indexedFinalGate seedPart2Row0365 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0365) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0365Mark00, checkedPart2Row0365Mark01, checkedPart2Row0365Mark02, checkedPart2Row0365Mark03, checkedPart2Row0365Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0365

theorem checkedPart2Row0366Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0366 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0366 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0366Mark00]; decide +kernel

theorem checkedPart2Row0366Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0366 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0366 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0366Mark01]; decide +kernel

theorem checkedPart2Row0366Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0366 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0366 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0366Mark02]; decide +kernel

theorem checkedPart2Row0366Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0366 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0366 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0366Mark03]; decide +kernel

theorem checkedPart2Row0366Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0366 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0366 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0366Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0366 : indexedFinalGate seedPart2Row0366 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0366) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0366Mark00, checkedPart2Row0366Mark01, checkedPart2Row0366Mark02, checkedPart2Row0366Mark03, checkedPart2Row0366Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0366

theorem checkedPart2Row0367Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0367 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0367 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0367Mark00]; decide +kernel

theorem checkedPart2Row0367Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0367 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0367 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0367Mark01]; decide +kernel

theorem checkedPart2Row0367Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0367 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0367 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0367Mark02]; decide +kernel

theorem checkedPart2Row0367Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0367 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0367 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0367Mark03]; decide +kernel

theorem checkedPart2Row0367Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0367 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0367 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0367Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0367 : indexedFinalGate seedPart2Row0367 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0367) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0367Mark00, checkedPart2Row0367Mark01, checkedPart2Row0367Mark02, checkedPart2Row0367Mark03, checkedPart2Row0367Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0367

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
