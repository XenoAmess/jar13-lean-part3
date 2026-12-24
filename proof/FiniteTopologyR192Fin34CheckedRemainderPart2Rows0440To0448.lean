module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0440To0448
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0440Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0440 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0440 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0440Mark00]; decide +kernel

theorem checkedPart2Row0440Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0440 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0440 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0440Mark01]; decide +kernel

theorem checkedPart2Row0440Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0440 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0440 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0440Mark02]; decide +kernel

theorem checkedPart2Row0440Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0440 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0440 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0440Mark03]; decide +kernel

theorem checkedPart2Row0440Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0440 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0440 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0440Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0440 : indexedFinalGate seedPart2Row0440 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0440) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0440Mark00, checkedPart2Row0440Mark01, checkedPart2Row0440Mark02, checkedPart2Row0440Mark03, checkedPart2Row0440Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0440

theorem checkedPart2Row0441Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0441 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0441 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0441Mark00]; decide +kernel

theorem checkedPart2Row0441Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0441 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0441 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0441Mark01]; decide +kernel

theorem checkedPart2Row0441Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0441 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0441 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0441Mark02]; decide +kernel

theorem checkedPart2Row0441Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0441 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0441 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0441Mark03]; decide +kernel

theorem checkedPart2Row0441Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0441 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0441 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0441Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0441 : indexedFinalGate seedPart2Row0441 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0441) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0441Mark00, checkedPart2Row0441Mark01, checkedPart2Row0441Mark02, checkedPart2Row0441Mark03, checkedPart2Row0441Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0441

theorem checkedPart2Row0442Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0442 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0442 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0442Mark00]; decide +kernel

theorem checkedPart2Row0442Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0442 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0442 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0442Mark01]; decide +kernel

theorem checkedPart2Row0442Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0442 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0442 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0442Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0442 : indexedFinalGate seedPart2Row0442 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0442) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0442Mark00, checkedPart2Row0442Mark01, checkedPart2Row0442Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0442

theorem checkedPart2Row0443Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0443 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0443 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0443Mark00]; decide +kernel

theorem checkedPart2Row0443Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0443 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0443 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0443Mark01]; decide +kernel

theorem checkedPart2Row0443Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0443 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0443 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0443Mark02]; decide +kernel

theorem checkedPart2Row0443Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0443 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0443 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0443Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0443 : indexedFinalGate seedPart2Row0443 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0443) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0443Mark00, checkedPart2Row0443Mark01, checkedPart2Row0443Mark02, checkedPart2Row0443Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0443

theorem checkedPart2Row0444Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0444 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0444 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0444Mark00]; decide +kernel

theorem checkedPart2Row0444Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0444 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0444 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0444Mark01]; decide +kernel

theorem checkedPart2Row0444Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0444 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0444 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0444Mark02]; decide +kernel

theorem checkedPart2Row0444Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0444 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0444 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0444Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0444 : indexedFinalGate seedPart2Row0444 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0444) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0444Mark00, checkedPart2Row0444Mark01, checkedPart2Row0444Mark02, checkedPart2Row0444Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0444

theorem checkedPart2Row0445Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0445 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0445 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0445Mark00]; decide +kernel

theorem checkedPart2Row0445Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0445 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0445 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0445Mark01]; decide +kernel

theorem checkedPart2Row0445Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0445 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0445 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0445Mark02]; decide +kernel

theorem checkedPart2Row0445Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0445 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0445 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0445Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0445 : indexedFinalGate seedPart2Row0445 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0445) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0445Mark00, checkedPart2Row0445Mark01, checkedPart2Row0445Mark02, checkedPart2Row0445Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0445

theorem checkedPart2Row0446Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0446 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0446 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0446Mark00]; decide +kernel

theorem checkedPart2Row0446Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0446 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0446 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0446Mark01]; decide +kernel

theorem checkedPart2Row0446Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0446 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0446 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0446Mark02]; decide +kernel

theorem checkedPart2Row0446Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0446 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0446 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0446Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0446 : indexedFinalGate seedPart2Row0446 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0446) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0446Mark00, checkedPart2Row0446Mark01, checkedPart2Row0446Mark02, checkedPart2Row0446Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0446

theorem checkedPart2Row0447Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0447 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0447 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0447Mark00]; decide +kernel

theorem checkedPart2Row0447Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0447 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0447 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0447Mark01]; decide +kernel

theorem checkedPart2Row0447Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0447 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0447 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0447Mark02]; decide +kernel

theorem checkedPart2Row0447Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0447 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0447 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0447Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0447 : indexedFinalGate seedPart2Row0447 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0447) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0447Mark00, checkedPart2Row0447Mark01, checkedPart2Row0447Mark02, checkedPart2Row0447Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0447

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
