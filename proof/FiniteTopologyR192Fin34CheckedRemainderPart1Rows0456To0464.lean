module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0456To0464
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0456Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0456 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0456 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0456Mark00]; decide +kernel

theorem checkedPart1Row0456Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0456 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0456 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0456Mark01]; decide +kernel

theorem checkedPart1Row0456Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0456 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0456 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0456Mark02]; decide +kernel

theorem checkedPart1Row0456Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0456 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0456 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0456Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0456 : indexedFinalGate seedPart1Row0456 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0456) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0456Mark00, checkedPart1Row0456Mark01, checkedPart1Row0456Mark02, checkedPart1Row0456Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0456

theorem checkedPart1Row0457Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0457 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0457 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0457Mark00]; decide +kernel

theorem checkedPart1Row0457Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0457 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0457 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0457Mark01]; decide +kernel

theorem checkedPart1Row0457Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0457 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0457 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0457Mark02]; decide +kernel

theorem checkedPart1Row0457Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0457 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0457 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0457Mark03]; decide +kernel

theorem checkedPart1Row0457Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0457 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0457 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0457Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0457 : indexedFinalGate seedPart1Row0457 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0457) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0457Mark00, checkedPart1Row0457Mark01, checkedPart1Row0457Mark02, checkedPart1Row0457Mark03, checkedPart1Row0457Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0457

theorem checkedPart1Row0458Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0458 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0458 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0458Mark00]; decide +kernel

theorem checkedPart1Row0458Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0458 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0458 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0458Mark01]; decide +kernel

theorem checkedPart1Row0458Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0458 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0458 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0458Mark02]; decide +kernel

theorem checkedPart1Row0458Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0458 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0458 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0458Mark03]; decide +kernel

theorem checkedPart1Row0458Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0458 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0458 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0458Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0458 : indexedFinalGate seedPart1Row0458 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0458) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0458Mark00, checkedPart1Row0458Mark01, checkedPart1Row0458Mark02, checkedPart1Row0458Mark03, checkedPart1Row0458Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0458

theorem checkedPart1Row0459Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0459 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0459 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0459Mark00]; decide +kernel

theorem checkedPart1Row0459Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0459 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0459 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0459Mark01]; decide +kernel

theorem checkedPart1Row0459Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0459 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0459 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0459Mark02]; decide +kernel

theorem checkedPart1Row0459Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0459 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0459 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0459Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0459 : indexedFinalGate seedPart1Row0459 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0459) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0459Mark00, checkedPart1Row0459Mark01, checkedPart1Row0459Mark02, checkedPart1Row0459Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0459

theorem checkedPart1Row0460Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0460 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0460 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0460Mark00]; decide +kernel

theorem checkedPart1Row0460Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0460 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0460 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0460Mark01]; decide +kernel

theorem checkedPart1Row0460Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0460 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0460 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0460Mark02]; decide +kernel

theorem checkedPart1Row0460Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0460 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0460 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0460Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0460 : indexedFinalGate seedPart1Row0460 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0460) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0460Mark00, checkedPart1Row0460Mark01, checkedPart1Row0460Mark02, checkedPart1Row0460Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0460

theorem checkedPart1Row0461Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0461 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0461 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0461Mark00]; decide +kernel

theorem checkedPart1Row0461Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0461 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0461 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0461Mark01]; decide +kernel

theorem checkedPart1Row0461Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0461 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0461 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0461Mark02]; decide +kernel

theorem checkedPart1Row0461Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0461 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0461 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0461Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0461 : indexedFinalGate seedPart1Row0461 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0461) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0461Mark00, checkedPart1Row0461Mark01, checkedPart1Row0461Mark02, checkedPart1Row0461Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0461

theorem checkedPart1Row0462Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0462 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0462 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0462Mark00]; decide +kernel

theorem checkedPart1Row0462Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0462 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0462 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0462Mark01]; decide +kernel

theorem checkedPart1Row0462Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0462 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0462 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0462Mark02]; decide +kernel

theorem checkedPart1Row0462Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0462 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0462 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0462Mark03]; decide +kernel

theorem checkedPart1Row0462Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0462 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0462 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0462Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0462 : indexedFinalGate seedPart1Row0462 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0462) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0462Mark00, checkedPart1Row0462Mark01, checkedPart1Row0462Mark02, checkedPart1Row0462Mark03, checkedPart1Row0462Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0462

theorem checkedPart1Row0463Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0463 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0463 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0463Mark00]; decide +kernel

theorem checkedPart1Row0463Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0463 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0463 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0463Mark01]; decide +kernel

theorem checkedPart1Row0463Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0463 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0463 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0463Mark02]; decide +kernel

theorem checkedPart1Row0463Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0463 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0463 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0463Mark03]; decide +kernel

theorem checkedPart1Row0463Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0463 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0463 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0463Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0463 : indexedFinalGate seedPart1Row0463 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0463) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0463Mark00, checkedPart1Row0463Mark01, checkedPart1Row0463Mark02, checkedPart1Row0463Mark03, checkedPart1Row0463Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0463

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
