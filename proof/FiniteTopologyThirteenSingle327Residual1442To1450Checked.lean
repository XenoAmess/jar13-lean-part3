module

public import FiniteTopologyThirteenSingle327Residual1442To1450Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1442Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1442 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1442 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1442Mark00]
  decide +kernel

theorem checkedPart2Row1442Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1442 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1442 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1442Mark01]
  decide +kernel

theorem checkedPart2Row1442Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1442 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1442 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1442Mark02]
  decide +kernel

theorem checkedPart2Row1442Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1442 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1442 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1442Mark03]
  decide +kernel

theorem checkedPart2Row1442Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1442 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1442 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1442Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1442 : indexedFinalGate seedPart2Row1442 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1442) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1442Mark00, checkedPart2Row1442Mark01, checkedPart2Row1442Mark02, checkedPart2Row1442Mark03, checkedPart2Row1442Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1442

theorem checkedPart2Row1443Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1443 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1443 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1443Mark00]
  decide +kernel

theorem checkedPart2Row1443Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1443 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1443 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1443Mark01]
  decide +kernel

theorem checkedPart2Row1443Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1443 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1443 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1443Mark02]
  decide +kernel

theorem checkedPart2Row1443Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1443 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1443 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1443Mark03]
  decide +kernel

theorem checkedPart2Row1443Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1443 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1443 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1443Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1443 : indexedFinalGate seedPart2Row1443 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1443) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1443Mark00, checkedPart2Row1443Mark01, checkedPart2Row1443Mark02, checkedPart2Row1443Mark03, checkedPart2Row1443Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1443

theorem checkedPart2Row1444Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1444 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1444 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1444Mark00]
  decide +kernel

theorem checkedPart2Row1444Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1444 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1444 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1444Mark01]
  decide +kernel

theorem checkedPart2Row1444Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1444 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1444 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1444Mark02]
  decide +kernel

theorem checkedPart2Row1444Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1444 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1444 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1444Mark03]
  decide +kernel

theorem checkedPart2Row1444Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1444 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1444 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1444Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1444 : indexedFinalGate seedPart2Row1444 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1444) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1444Mark00, checkedPart2Row1444Mark01, checkedPart2Row1444Mark02, checkedPart2Row1444Mark03, checkedPart2Row1444Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1444

theorem checkedPart2Row1445Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1445 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1445 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1445Mark00]
  decide +kernel

theorem checkedPart2Row1445Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1445 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1445 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1445Mark01]
  decide +kernel

theorem checkedPart2Row1445Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1445 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1445 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1445Mark02]
  decide +kernel

theorem checkedPart2Row1445Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1445 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1445 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1445Mark03]
  decide +kernel

theorem checkedPart2Row1445Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1445 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1445 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1445Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1445 : indexedFinalGate seedPart2Row1445 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1445) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1445Mark00, checkedPart2Row1445Mark01, checkedPart2Row1445Mark02, checkedPart2Row1445Mark03, checkedPart2Row1445Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1445

theorem checkedPart2Row1446Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1446 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1446 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1446Mark00]
  decide +kernel

theorem checkedPart2Row1446Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1446 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1446 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1446Mark01]
  decide +kernel

theorem checkedPart2Row1446Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1446 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1446 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1446Mark02]
  decide +kernel

theorem checkedPart2Row1446Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1446 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1446 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1446Mark03]
  decide +kernel

theorem checkedPart2Row1446Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1446 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1446 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1446Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1446 : indexedFinalGate seedPart2Row1446 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1446) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1446Mark00, checkedPart2Row1446Mark01, checkedPart2Row1446Mark02, checkedPart2Row1446Mark03, checkedPart2Row1446Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1446

theorem checkedPart2Row1447Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1447 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1447 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1447Mark00]
  decide +kernel

theorem checkedPart2Row1447Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1447 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1447 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1447Mark01]
  decide +kernel

theorem checkedPart2Row1447Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1447 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1447 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1447Mark02]
  decide +kernel

theorem checkedPart2Row1447Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1447 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1447 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1447Mark03]
  decide +kernel

theorem checkedPart2Row1447Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1447 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1447 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1447Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1447 : indexedFinalGate seedPart2Row1447 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1447) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1447Mark00, checkedPart2Row1447Mark01, checkedPart2Row1447Mark02, checkedPart2Row1447Mark03, checkedPart2Row1447Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1447

theorem checkedPart2Row1448Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1448 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1448 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1448Mark00]
  decide +kernel

theorem checkedPart2Row1448Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1448 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1448 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1448Mark01]
  decide +kernel

theorem checkedPart2Row1448Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1448 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1448 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1448Mark02]
  decide +kernel

theorem checkedPart2Row1448Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1448 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1448 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1448Mark03]
  decide +kernel

theorem checkedPart2Row1448Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1448 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1448 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1448Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1448 : indexedFinalGate seedPart2Row1448 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1448) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1448Mark00, checkedPart2Row1448Mark01, checkedPart2Row1448Mark02, checkedPart2Row1448Mark03, checkedPart2Row1448Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1448

theorem checkedPart2Row1449Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1449 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1449 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1449Mark00]
  decide +kernel

theorem checkedPart2Row1449Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1449 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1449 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1449Mark01]
  decide +kernel

theorem checkedPart2Row1449Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1449 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1449 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1449Mark02]
  decide +kernel

theorem checkedPart2Row1449Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1449 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1449 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1449Mark03]
  decide +kernel

theorem checkedPart2Row1449Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1449 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1449 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1449Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1449 : indexedFinalGate seedPart2Row1449 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1449) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1449Mark00, checkedPart2Row1449Mark01, checkedPart2Row1449Mark02, checkedPart2Row1449Mark03, checkedPart2Row1449Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1449

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
