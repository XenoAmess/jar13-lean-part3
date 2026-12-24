module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0368To0376
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0368Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0368 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0368 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0368Mark00]; decide +kernel

theorem checkedPart1Row0368Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0368 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0368 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0368Mark01]; decide +kernel

theorem checkedPart1Row0368Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0368 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0368 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0368Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0368 : indexedFinalGate seedPart1Row0368 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0368) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0368Mark00, checkedPart1Row0368Mark01, checkedPart1Row0368Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0368

theorem checkedPart1Row0369Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0369 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0369 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0369Mark00]; decide +kernel

theorem checkedPart1Row0369Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0369 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0369 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0369Mark01]; decide +kernel

theorem checkedPart1Row0369Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0369 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0369 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0369Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0369 : indexedFinalGate seedPart1Row0369 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0369) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0369Mark00, checkedPart1Row0369Mark01, checkedPart1Row0369Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0369

theorem checkedPart1Row0370Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0370 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0370 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0370Mark00]; decide +kernel

theorem checkedPart1Row0370Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0370 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0370 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0370Mark01]; decide +kernel

theorem checkedPart1Row0370Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0370 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0370 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0370Mark02]; decide +kernel

theorem checkedPart1Row0370Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0370 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0370 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0370Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0370 : indexedFinalGate seedPart1Row0370 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0370) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0370Mark00, checkedPart1Row0370Mark01, checkedPart1Row0370Mark02, checkedPart1Row0370Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0370

theorem checkedPart1Row0371Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0371 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0371 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0371Mark00]; decide +kernel

theorem checkedPart1Row0371Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0371 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0371 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0371Mark01]; decide +kernel

theorem checkedPart1Row0371Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0371 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0371 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0371Mark02]; decide +kernel

theorem checkedPart1Row0371Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0371 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0371 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0371Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0371 : indexedFinalGate seedPart1Row0371 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0371) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0371Mark00, checkedPart1Row0371Mark01, checkedPart1Row0371Mark02, checkedPart1Row0371Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0371

theorem checkedPart1Row0372Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0372 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0372 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0372Mark00]; decide +kernel

theorem checkedPart1Row0372Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0372 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0372 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0372Mark01]; decide +kernel

theorem checkedPart1Row0372Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0372 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0372 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0372Mark02]; decide +kernel

theorem checkedPart1Row0372Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0372 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0372 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0372Mark03]; decide +kernel

theorem checkedPart1Row0372Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0372 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0372 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0372Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0372 : indexedFinalGate seedPart1Row0372 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0372) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0372Mark00, checkedPart1Row0372Mark01, checkedPart1Row0372Mark02, checkedPart1Row0372Mark03, checkedPart1Row0372Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0372

theorem checkedPart1Row0373Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0373 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0373 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0373Mark00]; decide +kernel

theorem checkedPart1Row0373Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0373 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0373 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0373Mark01]; decide +kernel

theorem checkedPart1Row0373Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0373 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0373 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0373Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0373 : indexedFinalGate seedPart1Row0373 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0373) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0373Mark00, checkedPart1Row0373Mark01, checkedPart1Row0373Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0373

theorem checkedPart1Row0374Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0374 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0374 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0374Mark00]; decide +kernel

theorem checkedPart1Row0374Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0374 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0374 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0374Mark01]; decide +kernel

theorem checkedPart1Row0374Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0374 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0374 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0374Mark02]; decide +kernel

theorem checkedPart1Row0374Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0374 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0374 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0374Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0374 : indexedFinalGate seedPart1Row0374 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0374) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0374Mark00, checkedPart1Row0374Mark01, checkedPart1Row0374Mark02, checkedPart1Row0374Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0374

theorem checkedPart1Row0375Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0375 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0375 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0375Mark00]; decide +kernel

theorem checkedPart1Row0375Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0375 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0375 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0375Mark01]; decide +kernel

theorem checkedPart1Row0375Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0375 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0375 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0375Mark02]; decide +kernel

theorem checkedPart1Row0375Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0375 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0375 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0375Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0375 : indexedFinalGate seedPart1Row0375 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0375) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0375Mark00, checkedPart1Row0375Mark01, checkedPart1Row0375Mark02, checkedPart1Row0375Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0375

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
