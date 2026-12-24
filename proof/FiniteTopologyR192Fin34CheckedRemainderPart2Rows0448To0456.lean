module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0448To0456
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0448Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0448 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0448 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0448Mark00]; decide +kernel

theorem checkedPart2Row0448Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0448 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0448 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0448Mark01]; decide +kernel

theorem checkedPart2Row0448Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0448 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0448 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0448Mark02]; decide +kernel

theorem checkedPart2Row0448Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0448 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0448 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0448Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0448 : indexedFinalGate seedPart2Row0448 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0448) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0448Mark00, checkedPart2Row0448Mark01, checkedPart2Row0448Mark02, checkedPart2Row0448Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0448

theorem checkedPart2Row0449Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0449 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0449 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0449Mark00]; decide +kernel

theorem checkedPart2Row0449Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0449 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0449 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0449Mark01]; decide +kernel

theorem checkedPart2Row0449Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0449 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0449 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0449Mark02]; decide +kernel

theorem checkedPart2Row0449Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0449 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0449 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0449Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0449 : indexedFinalGate seedPart2Row0449 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0449) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0449Mark00, checkedPart2Row0449Mark01, checkedPart2Row0449Mark02, checkedPart2Row0449Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0449

theorem checkedPart2Row0450Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0450 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0450 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0450Mark00]; decide +kernel

theorem checkedPart2Row0450Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0450 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0450 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0450Mark01]; decide +kernel

theorem checkedPart2Row0450Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0450 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0450 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0450Mark02]; decide +kernel

theorem checkedPart2Row0450Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0450 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0450 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0450Mark03]; decide +kernel

theorem checkedPart2Row0450Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0450 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0450 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0450Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0450 : indexedFinalGate seedPart2Row0450 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0450) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0450Mark00, checkedPart2Row0450Mark01, checkedPart2Row0450Mark02, checkedPart2Row0450Mark03, checkedPart2Row0450Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0450

theorem checkedPart2Row0451Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0451 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0451 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0451Mark00]; decide +kernel

theorem checkedPart2Row0451Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0451 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0451 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0451Mark01]; decide +kernel

theorem checkedPart2Row0451Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0451 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0451 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0451Mark02]; decide +kernel

theorem checkedPart2Row0451Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0451 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0451 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0451Mark03]; decide +kernel

theorem checkedPart2Row0451Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0451 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0451 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0451Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0451 : indexedFinalGate seedPart2Row0451 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0451) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0451Mark00, checkedPart2Row0451Mark01, checkedPart2Row0451Mark02, checkedPart2Row0451Mark03, checkedPart2Row0451Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0451

theorem checkedPart2Row0452Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0452 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0452 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0452Mark00]; decide +kernel

theorem checkedPart2Row0452Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0452 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0452 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0452Mark01]; decide +kernel

theorem checkedPart2Row0452Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0452 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0452 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0452Mark02]; decide +kernel

theorem checkedPart2Row0452Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0452 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0452 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0452Mark03]; decide +kernel

theorem checkedPart2Row0452Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0452 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0452 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0452Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0452 : indexedFinalGate seedPart2Row0452 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0452) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0452Mark00, checkedPart2Row0452Mark01, checkedPart2Row0452Mark02, checkedPart2Row0452Mark03, checkedPart2Row0452Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0452

theorem checkedPart2Row0453Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0453 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0453 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0453Mark00]; decide +kernel

theorem checkedPart2Row0453Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0453 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0453 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0453Mark01]; decide +kernel

theorem checkedPart2Row0453Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0453 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0453 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0453Mark02]; decide +kernel

theorem checkedPart2Row0453Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0453 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0453 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0453Mark03]; decide +kernel

theorem checkedPart2Row0453Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0453 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0453 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0453Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0453 : indexedFinalGate seedPart2Row0453 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0453) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0453Mark00, checkedPart2Row0453Mark01, checkedPart2Row0453Mark02, checkedPart2Row0453Mark03, checkedPart2Row0453Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0453

theorem checkedPart2Row0454Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0454 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0454 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0454Mark00]; decide +kernel

theorem checkedPart2Row0454Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0454 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0454 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0454Mark01]; decide +kernel

theorem checkedPart2Row0454Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0454 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0454 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0454Mark02]; decide +kernel

theorem checkedPart2Row0454Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0454 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0454 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0454Mark03]; decide +kernel

theorem checkedPart2Row0454Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0454 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0454 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0454Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0454 : indexedFinalGate seedPart2Row0454 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0454) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0454Mark00, checkedPart2Row0454Mark01, checkedPart2Row0454Mark02, checkedPart2Row0454Mark03, checkedPart2Row0454Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0454

theorem checkedPart2Row0455Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0455 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0455 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0455Mark00]; decide +kernel

theorem checkedPart2Row0455Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0455 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0455 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0455Mark01]; decide +kernel

theorem checkedPart2Row0455Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0455 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0455 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0455Mark02]; decide +kernel

theorem checkedPart2Row0455Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0455 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0455 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0455Mark03]; decide +kernel

theorem checkedPart2Row0455Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0455 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0455 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0455Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0455 : indexedFinalGate seedPart2Row0455 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0455) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0455Mark00, checkedPart2Row0455Mark01, checkedPart2Row0455Mark02, checkedPart2Row0455Mark03, checkedPart2Row0455Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0455

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
