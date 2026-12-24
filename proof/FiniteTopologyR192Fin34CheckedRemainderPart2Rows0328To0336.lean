module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0328To0336
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0328Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0328 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0328 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0328Mark00]; decide +kernel

theorem checkedPart2Row0328Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0328 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0328 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0328Mark01]; decide +kernel

theorem checkedPart2Row0328Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0328 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0328 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0328Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0328 : indexedFinalGate seedPart2Row0328 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0328) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0328Mark00, checkedPart2Row0328Mark01, checkedPart2Row0328Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0328

theorem checkedPart2Row0329Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0329 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0329 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0329Mark00]; decide +kernel

theorem checkedPart2Row0329Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0329 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0329 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0329Mark01]; decide +kernel

theorem checkedPart2Row0329Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0329 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0329 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0329Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0329 : indexedFinalGate seedPart2Row0329 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0329) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0329Mark00, checkedPart2Row0329Mark01, checkedPart2Row0329Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0329

theorem checkedPart2Row0330Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0330 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0330 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0330Mark00]; decide +kernel

theorem checkedPart2Row0330Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0330 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0330 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0330Mark01]; decide +kernel

theorem checkedPart2Row0330Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0330 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0330 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0330Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0330 : indexedFinalGate seedPart2Row0330 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0330) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0330Mark00, checkedPart2Row0330Mark01, checkedPart2Row0330Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0330

theorem checkedPart2Row0331Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0331 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0331 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0331Mark00]; decide +kernel

theorem checkedPart2Row0331Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0331 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0331 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0331Mark01]; decide +kernel

theorem checkedPart2Row0331Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0331 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0331 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0331Mark02]; decide +kernel

theorem checkedPart2Row0331Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0331 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0331 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0331Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0331 : indexedFinalGate seedPart2Row0331 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0331) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0331Mark00, checkedPart2Row0331Mark01, checkedPart2Row0331Mark02, checkedPart2Row0331Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0331

theorem checkedPart2Row0332Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0332 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0332 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0332Mark00]; decide +kernel

theorem checkedPart2Row0332Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0332 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0332 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0332Mark01]; decide +kernel

theorem checkedPart2Row0332Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0332 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0332 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0332Mark02]; decide +kernel

theorem checkedPart2Row0332Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0332 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0332 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0332Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0332 : indexedFinalGate seedPart2Row0332 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0332) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0332Mark00, checkedPart2Row0332Mark01, checkedPart2Row0332Mark02, checkedPart2Row0332Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0332

theorem checkedPart2Row0333Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0333 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0333 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0333Mark00]; decide +kernel

theorem checkedPart2Row0333Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0333 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0333 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0333Mark01]; decide +kernel

theorem checkedPart2Row0333Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0333 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0333 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0333Mark02]; decide +kernel

theorem checkedPart2Row0333Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0333 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0333 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0333Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0333 : indexedFinalGate seedPart2Row0333 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0333) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0333Mark00, checkedPart2Row0333Mark01, checkedPart2Row0333Mark02, checkedPart2Row0333Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0333

theorem checkedPart2Row0334Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0334 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0334 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0334Mark00]; decide +kernel

theorem checkedPart2Row0334Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0334 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0334 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0334Mark01]; decide +kernel

theorem checkedPart2Row0334Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0334 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0334 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0334Mark02]; decide +kernel

theorem checkedPart2Row0334Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0334 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0334 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0334Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0334 : indexedFinalGate seedPart2Row0334 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0334) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0334Mark00, checkedPart2Row0334Mark01, checkedPart2Row0334Mark02, checkedPart2Row0334Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0334

theorem checkedPart2Row0335Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0335 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0335 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0335Mark00]; decide +kernel

theorem checkedPart2Row0335Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0335 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0335 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0335Mark01]; decide +kernel

theorem checkedPart2Row0335Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0335 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0335 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0335Mark02]; decide +kernel

theorem checkedPart2Row0335Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0335 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0335 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0335Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0335 : indexedFinalGate seedPart2Row0335 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0335) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0335Mark00, checkedPart2Row0335Mark01, checkedPart2Row0335Mark02, checkedPart2Row0335Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0335

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
