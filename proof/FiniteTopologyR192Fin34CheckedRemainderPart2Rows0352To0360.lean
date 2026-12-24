module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0352To0360
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0352Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0352 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0352 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0352Mark00]; decide +kernel

theorem checkedPart2Row0352Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0352 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0352 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0352Mark01]; decide +kernel

theorem checkedPart2Row0352Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0352 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0352 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0352Mark02]; decide +kernel

theorem checkedPart2Row0352Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0352 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0352 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0352Mark03]; decide +kernel

theorem checkedPart2Row0352Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0352 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0352 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0352Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0352 : indexedFinalGate seedPart2Row0352 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0352) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0352Mark00, checkedPart2Row0352Mark01, checkedPart2Row0352Mark02, checkedPart2Row0352Mark03, checkedPart2Row0352Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0352

theorem checkedPart2Row0353Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0353 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0353 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0353Mark00]; decide +kernel

theorem checkedPart2Row0353Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0353 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0353 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0353Mark01]; decide +kernel

theorem checkedPart2Row0353Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0353 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0353 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0353Mark02]; decide +kernel

theorem checkedPart2Row0353Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0353 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0353 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0353Mark03]; decide +kernel

theorem checkedPart2Row0353Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0353 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0353 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0353Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0353 : indexedFinalGate seedPart2Row0353 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0353) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0353Mark00, checkedPart2Row0353Mark01, checkedPart2Row0353Mark02, checkedPart2Row0353Mark03, checkedPart2Row0353Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0353

theorem checkedPart2Row0354Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0354 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0354 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0354Mark00]; decide +kernel

theorem checkedPart2Row0354Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0354 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0354 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0354Mark01]; decide +kernel

theorem checkedPart2Row0354Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0354 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0354 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0354Mark02]; decide +kernel

theorem checkedPart2Row0354Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0354 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0354 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0354Mark03]; decide +kernel

theorem checkedPart2Row0354Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0354 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0354 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0354Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0354 : indexedFinalGate seedPart2Row0354 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0354) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0354Mark00, checkedPart2Row0354Mark01, checkedPart2Row0354Mark02, checkedPart2Row0354Mark03, checkedPart2Row0354Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0354

theorem checkedPart2Row0355Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0355 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0355 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0355Mark00]; decide +kernel

theorem checkedPart2Row0355Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0355 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0355 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0355Mark01]; decide +kernel

theorem checkedPart2Row0355Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0355 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0355 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0355Mark02]; decide +kernel

theorem checkedPart2Row0355Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0355 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0355 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0355Mark03]; decide +kernel

theorem checkedPart2Row0355Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0355 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0355 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0355Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0355 : indexedFinalGate seedPart2Row0355 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0355) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0355Mark00, checkedPart2Row0355Mark01, checkedPart2Row0355Mark02, checkedPart2Row0355Mark03, checkedPart2Row0355Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0355

theorem checkedPart2Row0356Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0356 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0356 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0356Mark00]; decide +kernel

theorem checkedPart2Row0356Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0356 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0356 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0356Mark01]; decide +kernel

theorem checkedPart2Row0356Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0356 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0356 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0356Mark02]; decide +kernel

theorem checkedPart2Row0356Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0356 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0356 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0356Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0356 : indexedFinalGate seedPart2Row0356 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0356) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0356Mark00, checkedPart2Row0356Mark01, checkedPart2Row0356Mark02, checkedPart2Row0356Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0356

theorem checkedPart2Row0357Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0357 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0357 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0357Mark00]; decide +kernel

theorem checkedPart2Row0357Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0357 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0357 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0357Mark01]; decide +kernel

theorem checkedPart2Row0357Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0357 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0357 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0357Mark02]; decide +kernel

theorem checkedPart2Row0357Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0357 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0357 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0357Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0357 : indexedFinalGate seedPart2Row0357 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0357) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0357Mark00, checkedPart2Row0357Mark01, checkedPart2Row0357Mark02, checkedPart2Row0357Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0357

theorem checkedPart2Row0358Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0358 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0358 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0358Mark00]; decide +kernel

theorem checkedPart2Row0358Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0358 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0358 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0358Mark01]; decide +kernel

theorem checkedPart2Row0358Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0358 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0358 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0358Mark02]; decide +kernel

theorem checkedPart2Row0358Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0358 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0358 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0358Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0358 : indexedFinalGate seedPart2Row0358 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0358) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0358Mark00, checkedPart2Row0358Mark01, checkedPart2Row0358Mark02, checkedPart2Row0358Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0358

theorem checkedPart2Row0359Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0359 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0359 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0359Mark00]; decide +kernel

theorem checkedPart2Row0359Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0359 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0359 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0359Mark01]; decide +kernel

theorem checkedPart2Row0359Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0359 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0359 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0359Mark02]; decide +kernel

theorem checkedPart2Row0359Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0359 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0359 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0359Mark03]; decide +kernel

theorem checkedPart2Row0359Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0359 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0359 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0359Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0359 : indexedFinalGate seedPart2Row0359 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0359) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0359Mark00, checkedPart2Row0359Mark01, checkedPart2Row0359Mark02, checkedPart2Row0359Mark03, checkedPart2Row0359Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0359

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
