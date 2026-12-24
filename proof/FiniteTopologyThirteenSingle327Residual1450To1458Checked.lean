module

public import FiniteTopologyThirteenSingle327Residual1450To1458Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1450Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1450 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1450 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1450Mark00]
  decide +kernel

theorem checkedPart2Row1450Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1450 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1450 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1450Mark01]
  decide +kernel

theorem checkedPart2Row1450Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1450 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1450 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1450Mark02]
  decide +kernel

theorem checkedPart2Row1450Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1450 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1450 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1450Mark03]
  decide +kernel

theorem checkedPart2Row1450Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1450 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1450 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1450Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1450 : indexedFinalGate seedPart2Row1450 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1450) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1450Mark00, checkedPart2Row1450Mark01, checkedPart2Row1450Mark02, checkedPart2Row1450Mark03, checkedPart2Row1450Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1450

theorem checkedPart2Row1451Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1451 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1451 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1451Mark00]
  decide +kernel

theorem checkedPart2Row1451Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1451 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1451 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1451Mark01]
  decide +kernel

theorem checkedPart2Row1451Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1451 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1451 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1451Mark02]
  decide +kernel

theorem checkedPart2Row1451Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1451 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1451 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1451Mark03]
  decide +kernel

theorem checkedPart2Row1451Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1451 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1451 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1451Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1451 : indexedFinalGate seedPart2Row1451 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1451) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1451Mark00, checkedPart2Row1451Mark01, checkedPart2Row1451Mark02, checkedPart2Row1451Mark03, checkedPart2Row1451Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1451

theorem checkedPart2Row1452Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1452 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1452 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1452Mark01]
  decide +kernel

theorem checkedPart2Row1452Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1452 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1452 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1452Mark02]
  decide +kernel

theorem checkedPart2Row1452Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1452 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1452 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1452Mark03]
  decide +kernel

theorem checkedPart2Row1452Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1452 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1452 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1452Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1452 : indexedFinalGate seedPart2Row1452 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1452) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1452Mark01, checkedPart2Row1452Mark02, checkedPart2Row1452Mark03, checkedPart2Row1452Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1452

theorem checkedPart2Row1453Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1453 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1453 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1453Mark00]
  decide +kernel

theorem checkedPart2Row1453Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1453 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1453 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1453Mark01]
  decide +kernel

theorem checkedPart2Row1453Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1453 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1453 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1453Mark02]
  decide +kernel

theorem checkedPart2Row1453Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1453 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1453 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1453Mark03]
  decide +kernel

theorem checkedPart2Row1453Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1453 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1453 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1453Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1453 : indexedFinalGate seedPart2Row1453 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1453) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1453Mark00, checkedPart2Row1453Mark01, checkedPart2Row1453Mark02, checkedPart2Row1453Mark03, checkedPart2Row1453Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1453

theorem checkedPart2Row1454Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1454 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1454 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1454Mark00]
  decide +kernel

theorem checkedPart2Row1454Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1454 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1454 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1454Mark01]
  decide +kernel

theorem checkedPart2Row1454Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1454 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1454 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1454Mark02]
  decide +kernel

theorem checkedPart2Row1454Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1454 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1454 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1454Mark03]
  decide +kernel

theorem checkedPart2Row1454Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1454 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1454 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1454Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1454 : indexedFinalGate seedPart2Row1454 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1454) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1454Mark00, checkedPart2Row1454Mark01, checkedPart2Row1454Mark02, checkedPart2Row1454Mark03, checkedPart2Row1454Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1454

theorem checkedPart2Row1455Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1455 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1455 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1455Mark00]
  decide +kernel

theorem checkedPart2Row1455Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1455 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1455 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1455Mark01]
  decide +kernel

theorem checkedPart2Row1455Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1455 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1455 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1455Mark02]
  decide +kernel

theorem checkedPart2Row1455Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1455 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1455 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1455Mark03]
  decide +kernel

theorem checkedPart2Row1455Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1455 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1455 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1455Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1455 : indexedFinalGate seedPart2Row1455 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1455) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1455Mark00, checkedPart2Row1455Mark01, checkedPart2Row1455Mark02, checkedPart2Row1455Mark03, checkedPart2Row1455Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1455

theorem checkedPart2Row1456Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1456 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1456 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1456Mark00]
  decide +kernel

theorem checkedPart2Row1456Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1456 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1456 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1456Mark01]
  decide +kernel

theorem checkedPart2Row1456Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1456 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1456 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1456Mark02]
  decide +kernel

theorem checkedPart2Row1456Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1456 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1456 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1456Mark03]
  decide +kernel

theorem checkedPart2Row1456Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1456 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1456 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1456Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1456 : indexedFinalGate seedPart2Row1456 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1456) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1456Mark00, checkedPart2Row1456Mark01, checkedPart2Row1456Mark02, checkedPart2Row1456Mark03, checkedPart2Row1456Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1456

theorem checkedPart2Row1457Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1457 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1457 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1457Mark00]
  decide +kernel

theorem checkedPart2Row1457Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1457 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1457 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1457Mark01]
  decide +kernel

theorem checkedPart2Row1457Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1457 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1457 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1457Mark02]
  decide +kernel

theorem checkedPart2Row1457Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1457 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1457 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1457Mark03]
  decide +kernel

theorem checkedPart2Row1457Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1457 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1457 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1457Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1457 : indexedFinalGate seedPart2Row1457 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1457) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1457Mark00, checkedPart2Row1457Mark01, checkedPart2Row1457Mark02, checkedPart2Row1457Mark03, checkedPart2Row1457Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1457

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
