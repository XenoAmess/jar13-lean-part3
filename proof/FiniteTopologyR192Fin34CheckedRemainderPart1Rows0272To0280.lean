module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0272To0280
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0272Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0272 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0272 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0272Mark00]; decide +kernel

theorem checkedPart1Row0272Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0272 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0272 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0272Mark01]; decide +kernel

theorem checkedPart1Row0272Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0272 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0272 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0272Mark02]; decide +kernel

theorem checkedPart1Row0272Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0272 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0272 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0272Mark03]; decide +kernel

theorem checkedPart1Row0272Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0272 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0272 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0272Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0272 : indexedFinalGate seedPart1Row0272 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0272) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0272Mark00, checkedPart1Row0272Mark01, checkedPart1Row0272Mark02, checkedPart1Row0272Mark03, checkedPart1Row0272Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0272

theorem checkedPart1Row0273Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0273 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0273 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0273Mark00]; decide +kernel

theorem checkedPart1Row0273Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0273 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0273 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0273Mark01]; decide +kernel

theorem checkedPart1Row0273Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0273 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0273 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0273Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0273 : indexedFinalGate seedPart1Row0273 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0273) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0273Mark00, checkedPart1Row0273Mark01, checkedPart1Row0273Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0273

theorem checkedPart1Row0274Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0274 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0274 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0274Mark00]; decide +kernel

theorem checkedPart1Row0274Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0274 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0274 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0274Mark01]; decide +kernel

theorem checkedPart1Row0274Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0274 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0274 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0274Mark02]; decide +kernel

theorem checkedPart1Row0274Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0274 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0274 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0274Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0274 : indexedFinalGate seedPart1Row0274 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0274) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0274Mark00, checkedPart1Row0274Mark01, checkedPart1Row0274Mark02, checkedPart1Row0274Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0274

theorem checkedPart1Row0275Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0275 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0275 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0275Mark00]; decide +kernel

theorem checkedPart1Row0275Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0275 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0275 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0275Mark01]; decide +kernel

theorem checkedPart1Row0275Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0275 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0275 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0275Mark02]; decide +kernel

theorem checkedPart1Row0275Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0275 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0275 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0275Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0275 : indexedFinalGate seedPart1Row0275 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0275) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0275Mark00, checkedPart1Row0275Mark01, checkedPart1Row0275Mark02, checkedPart1Row0275Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0275

theorem checkedPart1Row0276Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0276 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0276 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0276Mark00]; decide +kernel

theorem checkedPart1Row0276Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0276 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0276 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0276Mark01]; decide +kernel

theorem checkedPart1Row0276Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0276 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0276 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0276Mark02]; decide +kernel

theorem checkedPart1Row0276Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0276 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0276 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0276Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0276 : indexedFinalGate seedPart1Row0276 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0276) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0276Mark00, checkedPart1Row0276Mark01, checkedPart1Row0276Mark02, checkedPart1Row0276Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0276

theorem checkedPart1Row0277Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0277 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0277 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0277Mark00]; decide +kernel

theorem checkedPart1Row0277Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0277 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0277 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0277Mark01]; decide +kernel

theorem checkedPart1Row0277Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0277 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0277 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0277Mark02]; decide +kernel

theorem checkedPart1Row0277Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0277 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0277 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0277Mark03]; decide +kernel

theorem checkedPart1Row0277Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0277 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0277 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0277Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0277 : indexedFinalGate seedPart1Row0277 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0277) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0277Mark00, checkedPart1Row0277Mark01, checkedPart1Row0277Mark02, checkedPart1Row0277Mark03, checkedPart1Row0277Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0277

theorem checkedPart1Row0278Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0278 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0278 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0278Mark00]; decide +kernel

theorem checkedPart1Row0278Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0278 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0278 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0278Mark01]; decide +kernel

theorem checkedPart1Row0278Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0278 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0278 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0278Mark02]; decide +kernel

theorem checkedPart1Row0278Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0278 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0278 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0278Mark03]; decide +kernel

theorem checkedPart1Row0278Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0278 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0278 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0278Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0278 : indexedFinalGate seedPart1Row0278 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0278) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0278Mark00, checkedPart1Row0278Mark01, checkedPart1Row0278Mark02, checkedPart1Row0278Mark03, checkedPart1Row0278Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0278

theorem checkedPart1Row0279Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0279 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0279 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0279Mark00]; decide +kernel

theorem checkedPart1Row0279Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0279 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0279 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0279Mark01]; decide +kernel

theorem checkedPart1Row0279Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0279 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0279 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0279Mark02]; decide +kernel

theorem checkedPart1Row0279Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0279 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0279 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0279Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0279 : indexedFinalGate seedPart1Row0279 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0279) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0279Mark00, checkedPart1Row0279Mark01, checkedPart1Row0279Mark02, checkedPart1Row0279Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0279

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
