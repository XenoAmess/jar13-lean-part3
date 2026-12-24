module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0328To0336
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0328Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0328 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0328 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0328Mark00]; decide +kernel

theorem checkedPart1Row0328Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0328 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0328 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0328Mark01]; decide +kernel

theorem checkedPart1Row0328Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0328 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0328 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0328Mark02]; decide +kernel

theorem checkedPart1Row0328Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0328 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0328 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0328Mark03]; decide +kernel

theorem checkedPart1Row0328Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0328 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0328 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0328Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0328 : indexedFinalGate seedPart1Row0328 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0328) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0328Mark00, checkedPart1Row0328Mark01, checkedPart1Row0328Mark02, checkedPart1Row0328Mark03, checkedPart1Row0328Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0328

theorem checkedPart1Row0329Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0329 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0329 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0329Mark00]; decide +kernel

theorem checkedPart1Row0329Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0329 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0329 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0329Mark01]; decide +kernel

theorem checkedPart1Row0329Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0329 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0329 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0329Mark02]; decide +kernel

theorem checkedPart1Row0329Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0329 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0329 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0329Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0329 : indexedFinalGate seedPart1Row0329 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0329) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0329Mark00, checkedPart1Row0329Mark01, checkedPart1Row0329Mark02, checkedPart1Row0329Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0329

theorem checkedPart1Row0330Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0330 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0330 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0330Mark00]; decide +kernel

theorem checkedPart1Row0330Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0330 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0330 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0330Mark01]; decide +kernel

theorem checkedPart1Row0330Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0330 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0330 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0330Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0330 : indexedFinalGate seedPart1Row0330 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0330) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0330Mark00, checkedPart1Row0330Mark01, checkedPart1Row0330Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0330

theorem checkedPart1Row0331Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0331 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0331 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0331Mark00]; decide +kernel

theorem checkedPart1Row0331Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0331 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0331 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0331Mark01]; decide +kernel

theorem checkedPart1Row0331Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0331 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0331 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0331Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0331 : indexedFinalGate seedPart1Row0331 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0331) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0331Mark00, checkedPart1Row0331Mark01, checkedPart1Row0331Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0331

theorem checkedPart1Row0332Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0332 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0332 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0332Mark00]; decide +kernel

theorem checkedPart1Row0332Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0332 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0332 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0332Mark01]; decide +kernel

theorem checkedPart1Row0332Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0332 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0332 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0332Mark02]; decide +kernel

theorem checkedPart1Row0332Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0332 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0332 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0332Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0332 : indexedFinalGate seedPart1Row0332 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0332) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0332Mark00, checkedPart1Row0332Mark01, checkedPart1Row0332Mark02, checkedPart1Row0332Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0332

theorem checkedPart1Row0333Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0333 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0333 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0333Mark00]; decide +kernel

theorem checkedPart1Row0333Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0333 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0333 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0333Mark01]; decide +kernel

theorem checkedPart1Row0333Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0333 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0333 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0333Mark02]; decide +kernel

theorem checkedPart1Row0333Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0333 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0333 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0333Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0333 : indexedFinalGate seedPart1Row0333 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0333) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0333Mark00, checkedPart1Row0333Mark01, checkedPart1Row0333Mark02, checkedPart1Row0333Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0333

theorem checkedPart1Row0334Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0334 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0334 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0334Mark00]; decide +kernel

theorem checkedPart1Row0334Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0334 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0334 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0334Mark01]; decide +kernel

theorem checkedPart1Row0334Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0334 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0334 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0334Mark02]; decide +kernel

theorem checkedPart1Row0334Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0334 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0334 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0334Mark03]; decide +kernel

theorem checkedPart1Row0334Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0334 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0334 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0334Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0334 : indexedFinalGate seedPart1Row0334 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0334) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0334Mark00, checkedPart1Row0334Mark01, checkedPart1Row0334Mark02, checkedPart1Row0334Mark03, checkedPart1Row0334Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0334

theorem checkedPart1Row0335Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0335 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0335 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0335Mark00]; decide +kernel

theorem checkedPart1Row0335Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0335 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0335 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0335Mark01]; decide +kernel

theorem checkedPart1Row0335Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0335 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0335 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0335Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0335 : indexedFinalGate seedPart1Row0335 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0335) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0335Mark00, checkedPart1Row0335Mark01, checkedPart1Row0335Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0335

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
