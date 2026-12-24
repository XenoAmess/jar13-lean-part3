module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0336To0344
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0336Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0336 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0336 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0336Mark00]; decide +kernel

theorem checkedPart1Row0336Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0336 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0336 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0336Mark01]; decide +kernel

theorem checkedPart1Row0336Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0336 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0336 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0336Mark02]; decide +kernel

theorem checkedPart1Row0336Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0336 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0336 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0336Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0336 : indexedFinalGate seedPart1Row0336 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0336) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0336Mark00, checkedPart1Row0336Mark01, checkedPart1Row0336Mark02, checkedPart1Row0336Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0336

theorem checkedPart1Row0337Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0337 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0337 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0337Mark00]; decide +kernel

theorem checkedPart1Row0337Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0337 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0337 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0337Mark01]; decide +kernel

theorem checkedPart1Row0337Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0337 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0337 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0337Mark02]; decide +kernel

theorem checkedPart1Row0337Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0337 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0337 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0337Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0337 : indexedFinalGate seedPart1Row0337 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0337) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0337Mark00, checkedPart1Row0337Mark01, checkedPart1Row0337Mark02, checkedPart1Row0337Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0337

theorem checkedPart1Row0338Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0338 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0338 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0338Mark00]; decide +kernel

theorem checkedPart1Row0338Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0338 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0338 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0338Mark01]; decide +kernel

theorem checkedPart1Row0338Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0338 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0338 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0338Mark02]; decide +kernel

theorem checkedPart1Row0338Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0338 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0338 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0338Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0338 : indexedFinalGate seedPart1Row0338 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0338) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0338Mark00, checkedPart1Row0338Mark01, checkedPart1Row0338Mark02, checkedPart1Row0338Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0338

theorem checkedPart1Row0339Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0339 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0339 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0339Mark00]; decide +kernel

theorem checkedPart1Row0339Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0339 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0339 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0339Mark01]; decide +kernel

theorem checkedPart1Row0339Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0339 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0339 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0339Mark02]; decide +kernel

theorem checkedPart1Row0339Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0339 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0339 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0339Mark03]; decide +kernel

theorem checkedPart1Row0339Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0339 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0339 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0339Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0339 : indexedFinalGate seedPart1Row0339 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0339) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0339Mark00, checkedPart1Row0339Mark01, checkedPart1Row0339Mark02, checkedPart1Row0339Mark03, checkedPart1Row0339Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0339

theorem checkedPart1Row0340Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0340 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0340 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0340Mark00]; decide +kernel

theorem checkedPart1Row0340Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0340 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0340 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0340Mark01]; decide +kernel

theorem checkedPart1Row0340Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0340 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0340 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0340Mark02]; decide +kernel

theorem checkedPart1Row0340Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0340 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0340 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0340Mark03]; decide +kernel

theorem checkedPart1Row0340Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0340 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0340 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0340Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0340 : indexedFinalGate seedPart1Row0340 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0340) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0340Mark00, checkedPart1Row0340Mark01, checkedPart1Row0340Mark02, checkedPart1Row0340Mark03, checkedPart1Row0340Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0340

theorem checkedPart1Row0341Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0341 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0341 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0341Mark00]; decide +kernel

theorem checkedPart1Row0341Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0341 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0341 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0341Mark01]; decide +kernel

theorem checkedPart1Row0341Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0341 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0341 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0341Mark02]; decide +kernel

theorem checkedPart1Row0341Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0341 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0341 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0341Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0341 : indexedFinalGate seedPart1Row0341 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0341) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0341Mark00, checkedPart1Row0341Mark01, checkedPart1Row0341Mark02, checkedPart1Row0341Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0341

theorem checkedPart1Row0342Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0342 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0342 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0342Mark00]; decide +kernel

theorem checkedPart1Row0342Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0342 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0342 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0342Mark01]; decide +kernel

theorem checkedPart1Row0342Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0342 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0342 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0342Mark02]; decide +kernel

theorem checkedPart1Row0342Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0342 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0342 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0342Mark03]; decide +kernel

theorem checkedPart1Row0342Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0342 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0342 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0342Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0342 : indexedFinalGate seedPart1Row0342 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0342) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0342Mark00, checkedPart1Row0342Mark01, checkedPart1Row0342Mark02, checkedPart1Row0342Mark03, checkedPart1Row0342Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0342

theorem checkedPart1Row0343Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0343 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0343 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0343Mark00]; decide +kernel

theorem checkedPart1Row0343Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0343 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0343 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0343Mark01]; decide +kernel

theorem checkedPart1Row0343Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0343 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0343 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0343Mark02]; decide +kernel

theorem checkedPart1Row0343Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0343 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0343 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0343Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0343 : indexedFinalGate seedPart1Row0343 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0343) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0343Mark00, checkedPart1Row0343Mark01, checkedPart1Row0343Mark02, checkedPart1Row0343Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0343

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
