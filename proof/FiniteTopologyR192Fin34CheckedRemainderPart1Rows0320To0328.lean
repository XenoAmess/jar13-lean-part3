module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0320To0328
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0320Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0320 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0320 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0320Mark00]; decide +kernel

theorem checkedPart1Row0320Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0320 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0320 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0320Mark01]; decide +kernel

theorem checkedPart1Row0320Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0320 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0320 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0320Mark02]; decide +kernel

theorem checkedPart1Row0320Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0320 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0320 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0320Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0320 : indexedFinalGate seedPart1Row0320 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0320) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0320Mark00, checkedPart1Row0320Mark01, checkedPart1Row0320Mark02, checkedPart1Row0320Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0320

theorem checkedPart1Row0321Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0321 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0321 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0321Mark00]; decide +kernel

theorem checkedPart1Row0321Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0321 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0321 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0321Mark01]; decide +kernel

theorem checkedPart1Row0321Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0321 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0321 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0321Mark02]; decide +kernel

theorem checkedPart1Row0321Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0321 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0321 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0321Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0321 : indexedFinalGate seedPart1Row0321 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0321) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0321Mark00, checkedPart1Row0321Mark01, checkedPart1Row0321Mark02, checkedPart1Row0321Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0321

theorem checkedPart1Row0322Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0322 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0322 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0322Mark00]; decide +kernel

theorem checkedPart1Row0322Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0322 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0322 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0322Mark01]; decide +kernel

theorem checkedPart1Row0322Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0322 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0322 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0322Mark02]; decide +kernel

theorem checkedPart1Row0322Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0322 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0322 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0322Mark03]; decide +kernel

theorem checkedPart1Row0322Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0322 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0322 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0322Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0322 : indexedFinalGate seedPart1Row0322 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0322) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0322Mark00, checkedPart1Row0322Mark01, checkedPart1Row0322Mark02, checkedPart1Row0322Mark03, checkedPart1Row0322Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0322

theorem checkedPart1Row0323Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0323 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0323 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0323Mark00]; decide +kernel

theorem checkedPart1Row0323Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0323 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0323 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0323Mark01]; decide +kernel

theorem checkedPart1Row0323Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0323 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0323 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0323Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0323 : indexedFinalGate seedPart1Row0323 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0323) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0323Mark00, checkedPart1Row0323Mark01, checkedPart1Row0323Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0323

theorem checkedPart1Row0324Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0324 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0324 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0324Mark00]; decide +kernel

theorem checkedPart1Row0324Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0324 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0324 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0324Mark01]; decide +kernel

theorem checkedPart1Row0324Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0324 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0324 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0324Mark02]; decide +kernel

theorem checkedPart1Row0324Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0324 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0324 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0324Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0324 : indexedFinalGate seedPart1Row0324 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0324) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0324Mark00, checkedPart1Row0324Mark01, checkedPart1Row0324Mark02, checkedPart1Row0324Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0324

theorem checkedPart1Row0325Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0325 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0325 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0325Mark00]; decide +kernel

theorem checkedPart1Row0325Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0325 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0325 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0325Mark01]; decide +kernel

theorem checkedPart1Row0325Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0325 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0325 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0325Mark02]; decide +kernel

theorem checkedPart1Row0325Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0325 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0325 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0325Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0325 : indexedFinalGate seedPart1Row0325 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0325) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0325Mark00, checkedPart1Row0325Mark01, checkedPart1Row0325Mark02, checkedPart1Row0325Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0325

theorem checkedPart1Row0326Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0326 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0326 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0326Mark00]; decide +kernel

theorem checkedPart1Row0326Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0326 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0326 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0326Mark01]; decide +kernel

theorem checkedPart1Row0326Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0326 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0326 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0326Mark02]; decide +kernel

theorem checkedPart1Row0326Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0326 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0326 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0326Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0326 : indexedFinalGate seedPart1Row0326 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0326) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0326Mark00, checkedPart1Row0326Mark01, checkedPart1Row0326Mark02, checkedPart1Row0326Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0326

theorem checkedPart1Row0327Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0327 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0327 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0327Mark00]; decide +kernel

theorem checkedPart1Row0327Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0327 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0327 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0327Mark01]; decide +kernel

theorem checkedPart1Row0327Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0327 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0327 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0327Mark02]; decide +kernel

theorem checkedPart1Row0327Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0327 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0327 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0327Mark03]; decide +kernel

theorem checkedPart1Row0327Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0327 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0327 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0327Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0327 : indexedFinalGate seedPart1Row0327 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0327) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0327Mark00, checkedPart1Row0327Mark01, checkedPart1Row0327Mark02, checkedPart1Row0327Mark03, checkedPart1Row0327Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0327

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
