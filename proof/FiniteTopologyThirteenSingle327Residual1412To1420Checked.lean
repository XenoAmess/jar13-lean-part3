module

public import FiniteTopologyThirteenSingle327Residual1412To1420Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1412Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1412 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1412 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1412Mark00]
  decide +kernel

theorem checkedPart2Row1412Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1412 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1412 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1412Mark01]
  decide +kernel

theorem checkedPart2Row1412Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1412 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1412 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1412Mark02]
  decide +kernel

theorem checkedPart2Row1412Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1412 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1412 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1412Mark03]
  decide +kernel

theorem indexed_final_gate_part2_row_1412 : indexedFinalGate seedPart2Row1412 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1412) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1412Mark00, checkedPart2Row1412Mark01, checkedPart2Row1412Mark02, checkedPart2Row1412Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1412

theorem checkedPart2Row1413Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1413 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1413 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1413Mark00]
  decide +kernel

theorem checkedPart2Row1413Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1413 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1413 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1413Mark01]
  decide +kernel

theorem checkedPart2Row1413Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1413 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1413 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1413Mark02]
  decide +kernel

theorem checkedPart2Row1413Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1413 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1413 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1413Mark03]
  decide +kernel

theorem checkedPart2Row1413Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1413 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1413 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1413Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1413 : indexedFinalGate seedPart2Row1413 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1413) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1413Mark00, checkedPart2Row1413Mark01, checkedPart2Row1413Mark02, checkedPart2Row1413Mark03, checkedPart2Row1413Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1413

theorem checkedPart2Row1414Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1414 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1414 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1414Mark00]
  decide +kernel

theorem checkedPart2Row1414Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1414 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1414 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1414Mark01]
  decide +kernel

theorem checkedPart2Row1414Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1414 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1414 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1414Mark02]
  decide +kernel

theorem checkedPart2Row1414Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1414 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1414 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1414Mark03]
  decide +kernel

theorem checkedPart2Row1414Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1414 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1414 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1414Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1414 : indexedFinalGate seedPart2Row1414 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1414) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1414Mark00, checkedPart2Row1414Mark01, checkedPart2Row1414Mark02, checkedPart2Row1414Mark03, checkedPart2Row1414Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1414

theorem checkedPart2Row1415Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1415 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1415 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1415Mark00]
  decide +kernel

theorem checkedPart2Row1415Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1415 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1415 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1415Mark01]
  decide +kernel

theorem checkedPart2Row1415Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1415 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1415 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1415Mark02]
  decide +kernel

theorem checkedPart2Row1415Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1415 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1415 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1415Mark03]
  decide +kernel

theorem checkedPart2Row1415Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1415 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1415 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1415Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1415 : indexedFinalGate seedPart2Row1415 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1415) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1415Mark00, checkedPart2Row1415Mark01, checkedPart2Row1415Mark02, checkedPart2Row1415Mark03, checkedPart2Row1415Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1415

theorem checkedPart2Row1416Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1416 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1416 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1416Mark00]
  decide +kernel

theorem checkedPart2Row1416Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1416 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1416 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1416Mark01]
  decide +kernel

theorem checkedPart2Row1416Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1416 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1416 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1416Mark02]
  decide +kernel

theorem checkedPart2Row1416Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1416 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1416 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1416Mark03]
  decide +kernel

theorem checkedPart2Row1416Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1416 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1416 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1416Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1416 : indexedFinalGate seedPart2Row1416 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1416) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1416Mark00, checkedPart2Row1416Mark01, checkedPart2Row1416Mark02, checkedPart2Row1416Mark03, checkedPart2Row1416Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1416

theorem checkedPart2Row1417Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1417 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1417 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1417Mark00]
  decide +kernel

theorem checkedPart2Row1417Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1417 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1417 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1417Mark01]
  decide +kernel

theorem checkedPart2Row1417Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1417 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1417 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1417Mark02]
  decide +kernel

theorem checkedPart2Row1417Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1417 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1417 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1417Mark03]
  decide +kernel

theorem checkedPart2Row1417Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1417 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1417 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1417Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1417 : indexedFinalGate seedPart2Row1417 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1417) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1417Mark00, checkedPart2Row1417Mark01, checkedPart2Row1417Mark02, checkedPart2Row1417Mark03, checkedPart2Row1417Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1417

theorem checkedPart2Row1418Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1418 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1418 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1418Mark00]
  decide +kernel

theorem checkedPart2Row1418Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1418 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1418 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1418Mark01]
  decide +kernel

theorem checkedPart2Row1418Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1418 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1418 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1418Mark02]
  decide +kernel

theorem checkedPart2Row1418Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1418 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1418 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1418Mark03]
  decide +kernel

theorem checkedPart2Row1418Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1418 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1418 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1418Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1418 : indexedFinalGate seedPart2Row1418 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1418) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1418Mark00, checkedPart2Row1418Mark01, checkedPart2Row1418Mark02, checkedPart2Row1418Mark03, checkedPart2Row1418Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1418

theorem checkedPart2Row1419Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1419 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1419 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1419Mark00]
  decide +kernel

theorem checkedPart2Row1419Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1419 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1419 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1419Mark01]
  decide +kernel

theorem checkedPart2Row1419Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1419 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1419 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1419Mark02]
  decide +kernel

theorem checkedPart2Row1419Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1419 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1419 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1419Mark03]
  decide +kernel

theorem checkedPart2Row1419Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1419 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1419 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1419Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1419 : indexedFinalGate seedPart2Row1419 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1419) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1419Mark00, checkedPart2Row1419Mark01, checkedPart2Row1419Mark02, checkedPart2Row1419Mark03, checkedPart2Row1419Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1419

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
