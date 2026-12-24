module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0384To0392
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0384Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0384 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0384 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0384Mark00]; decide +kernel

theorem checkedPart2Row0384Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0384 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0384 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0384Mark01]; decide +kernel

theorem checkedPart2Row0384Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0384 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0384 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0384Mark02]; decide +kernel

theorem checkedPart2Row0384Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0384 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0384 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0384Mark03]; decide +kernel

theorem checkedPart2Row0384Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0384 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0384 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0384Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0384 : indexedFinalGate seedPart2Row0384 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0384) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0384Mark00, checkedPart2Row0384Mark01, checkedPart2Row0384Mark02, checkedPart2Row0384Mark03, checkedPart2Row0384Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0384

theorem checkedPart2Row0385Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0385 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0385 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0385Mark00]; decide +kernel

theorem checkedPart2Row0385Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0385 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0385 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0385Mark01]; decide +kernel

theorem checkedPart2Row0385Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0385 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0385 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0385Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0385 : indexedFinalGate seedPart2Row0385 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0385) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0385Mark00, checkedPart2Row0385Mark01, checkedPart2Row0385Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0385

theorem checkedPart2Row0386Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0386 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0386 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0386Mark00]; decide +kernel

theorem checkedPart2Row0386Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0386 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0386 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0386Mark01]; decide +kernel

theorem checkedPart2Row0386Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0386 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0386 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0386Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0386 : indexedFinalGate seedPart2Row0386 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0386) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0386Mark00, checkedPart2Row0386Mark01, checkedPart2Row0386Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0386

theorem checkedPart2Row0387Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0387 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0387 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0387Mark00]; decide +kernel

theorem checkedPart2Row0387Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0387 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0387 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0387Mark01]; decide +kernel

theorem checkedPart2Row0387Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0387 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0387 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0387Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0387 : indexedFinalGate seedPart2Row0387 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0387) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0387Mark00, checkedPart2Row0387Mark01, checkedPart2Row0387Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0387

theorem checkedPart2Row0388Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0388 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0388 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0388Mark00]; decide +kernel

theorem checkedPart2Row0388Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0388 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0388 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0388Mark01]; decide +kernel

theorem checkedPart2Row0388Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0388 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0388 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0388Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0388 : indexedFinalGate seedPart2Row0388 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0388) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0388Mark00, checkedPart2Row0388Mark01, checkedPart2Row0388Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0388

theorem checkedPart2Row0389Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0389 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0389 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0389Mark00]; decide +kernel

theorem checkedPart2Row0389Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0389 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0389 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0389Mark01]; decide +kernel

theorem checkedPart2Row0389Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0389 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0389 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0389Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0389 : indexedFinalGate seedPart2Row0389 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0389) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0389Mark00, checkedPart2Row0389Mark01, checkedPart2Row0389Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0389

theorem checkedPart2Row0390Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0390 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0390 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0390Mark00]; decide +kernel

theorem checkedPart2Row0390Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0390 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0390 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0390Mark01]; decide +kernel

theorem checkedPart2Row0390Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0390 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0390 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0390Mark02]; decide +kernel

theorem checkedPart2Row0390Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0390 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0390 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0390Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0390 : indexedFinalGate seedPart2Row0390 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0390) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0390Mark00, checkedPart2Row0390Mark01, checkedPart2Row0390Mark02, checkedPart2Row0390Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0390

theorem checkedPart2Row0391Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0391 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0391 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0391Mark00]; decide +kernel

theorem checkedPart2Row0391Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0391 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0391 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0391Mark01]; decide +kernel

theorem checkedPart2Row0391Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0391 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0391 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0391Mark02]; decide +kernel

theorem checkedPart2Row0391Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0391 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0391 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0391Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0391 : indexedFinalGate seedPart2Row0391 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0391) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0391Mark00, checkedPart2Row0391Mark01, checkedPart2Row0391Mark02, checkedPart2Row0391Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0391

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
