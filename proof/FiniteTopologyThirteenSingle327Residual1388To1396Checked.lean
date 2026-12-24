module

public import FiniteTopologyThirteenSingle327Residual1388To1396Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1388Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1388 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1388 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1388Mark00]
  decide +kernel

theorem checkedPart2Row1388Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1388 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1388 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1388Mark01]
  decide +kernel

theorem checkedPart2Row1388Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1388 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1388 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1388Mark02]
  decide +kernel

theorem checkedPart2Row1388Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1388 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1388 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1388Mark03]
  decide +kernel

theorem checkedPart2Row1388Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1388 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1388 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1388Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1388 : indexedFinalGate seedPart2Row1388 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1388) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1388Mark00, checkedPart2Row1388Mark01, checkedPart2Row1388Mark02, checkedPart2Row1388Mark03, checkedPart2Row1388Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1388

theorem checkedPart2Row1389Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1389 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1389 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1389Mark00]
  decide +kernel

theorem checkedPart2Row1389Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1389 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1389 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1389Mark01]
  decide +kernel

theorem checkedPart2Row1389Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1389 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1389 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1389Mark02]
  decide +kernel

theorem checkedPart2Row1389Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1389 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1389 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1389Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1389 : indexedFinalGate seedPart2Row1389 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1389) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1389Mark00, checkedPart2Row1389Mark01, checkedPart2Row1389Mark02, checkedPart2Row1389Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1389

theorem checkedPart2Row1390Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1390 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1390 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1390Mark00]
  decide +kernel

theorem checkedPart2Row1390Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1390 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1390 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1390Mark01]
  decide +kernel

theorem checkedPart2Row1390Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1390 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1390 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1390Mark02]
  decide +kernel

theorem checkedPart2Row1390Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1390 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1390 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1390Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1390 : indexedFinalGate seedPart2Row1390 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1390) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1390Mark00, checkedPart2Row1390Mark01, checkedPart2Row1390Mark02, checkedPart2Row1390Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1390

theorem checkedPart2Row1391Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1391 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1391 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1391Mark00]
  decide +kernel

theorem checkedPart2Row1391Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1391 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1391 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1391Mark01]
  decide +kernel

theorem checkedPart2Row1391Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1391 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1391 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1391Mark02]
  decide +kernel

theorem checkedPart2Row1391Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1391 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1391 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1391Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1391 : indexedFinalGate seedPart2Row1391 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1391) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1391Mark00, checkedPart2Row1391Mark01, checkedPart2Row1391Mark02, checkedPart2Row1391Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1391

theorem checkedPart2Row1392Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1392 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1392 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1392Mark00]
  decide +kernel

theorem checkedPart2Row1392Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1392 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1392 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1392Mark01]
  decide +kernel

theorem checkedPart2Row1392Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1392 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1392 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1392Mark02]
  decide +kernel

theorem checkedPart2Row1392Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1392 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1392 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1392Mark03]
  decide +kernel

theorem checkedPart2Row1392Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1392 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1392 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1392Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1392 : indexedFinalGate seedPart2Row1392 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1392) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1392Mark00, checkedPart2Row1392Mark01, checkedPart2Row1392Mark02, checkedPart2Row1392Mark03, checkedPart2Row1392Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1392

theorem checkedPart2Row1393Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1393 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1393 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1393Mark00]
  decide +kernel

theorem checkedPart2Row1393Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1393 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1393 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1393Mark01]
  decide +kernel

theorem checkedPart2Row1393Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1393 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1393 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1393Mark02]
  decide +kernel

theorem checkedPart2Row1393Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1393 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1393 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1393Mark03]
  decide +kernel

theorem checkedPart2Row1393Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1393 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1393 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1393Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1393 : indexedFinalGate seedPart2Row1393 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1393) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1393Mark00, checkedPart2Row1393Mark01, checkedPart2Row1393Mark02, checkedPart2Row1393Mark03, checkedPart2Row1393Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1393

theorem checkedPart2Row1394Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1394 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1394 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1394Mark00]
  decide +kernel

theorem checkedPart2Row1394Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1394 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1394 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1394Mark01]
  decide +kernel

theorem checkedPart2Row1394Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1394 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1394 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1394Mark02]
  decide +kernel

theorem checkedPart2Row1394Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1394 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1394 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1394Mark03]
  decide +kernel

theorem checkedPart2Row1394Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1394 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1394 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1394Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1394 : indexedFinalGate seedPart2Row1394 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1394) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1394Mark00, checkedPart2Row1394Mark01, checkedPart2Row1394Mark02, checkedPart2Row1394Mark03, checkedPart2Row1394Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1394

theorem checkedPart2Row1395Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1395 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1395 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1395Mark00]
  decide +kernel

theorem checkedPart2Row1395Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1395 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1395 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1395Mark01]
  decide +kernel

theorem checkedPart2Row1395Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1395 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1395 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1395Mark02]
  decide +kernel

theorem checkedPart2Row1395Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1395 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1395 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1395Mark03]
  decide +kernel

theorem checkedPart2Row1395Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1395 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1395 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1395Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1395 : indexedFinalGate seedPart2Row1395 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1395) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1395Mark00, checkedPart2Row1395Mark01, checkedPart2Row1395Mark02, checkedPart2Row1395Mark03, checkedPart2Row1395Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1395

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
