module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0272To0280
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0272Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0272 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0272 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0272Mark00]; decide +kernel

theorem checkedPart2Row0272Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0272 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0272 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0272Mark01]; decide +kernel

theorem checkedPart2Row0272Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0272 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0272 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0272Mark02]; decide +kernel

theorem checkedPart2Row0272Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0272 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0272 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0272Mark03]; decide +kernel

theorem checkedPart2Row0272Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0272 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0272 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0272Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0272 : indexedFinalGate seedPart2Row0272 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0272) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0272Mark00, checkedPart2Row0272Mark01, checkedPart2Row0272Mark02, checkedPart2Row0272Mark03, checkedPart2Row0272Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0272

theorem checkedPart2Row0273Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0273 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0273 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0273Mark00]; decide +kernel

theorem checkedPart2Row0273Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0273 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0273 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0273Mark01]; decide +kernel

theorem checkedPart2Row0273Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0273 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0273 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0273Mark02]; decide +kernel

theorem checkedPart2Row0273Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0273 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0273 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0273Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0273 : indexedFinalGate seedPart2Row0273 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0273) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0273Mark00, checkedPart2Row0273Mark01, checkedPart2Row0273Mark02, checkedPart2Row0273Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0273

theorem checkedPart2Row0274Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0274 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0274 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0274Mark00]; decide +kernel

theorem checkedPart2Row0274Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0274 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0274 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0274Mark01]; decide +kernel

theorem checkedPart2Row0274Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0274 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0274 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0274Mark02]; decide +kernel

theorem checkedPart2Row0274Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0274 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0274 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0274Mark03]; decide +kernel

theorem checkedPart2Row0274Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0274 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0274 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0274Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0274 : indexedFinalGate seedPart2Row0274 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0274) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0274Mark00, checkedPart2Row0274Mark01, checkedPart2Row0274Mark02, checkedPart2Row0274Mark03, checkedPart2Row0274Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0274

theorem checkedPart2Row0275Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0275 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0275 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0275Mark00]; decide +kernel

theorem checkedPart2Row0275Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0275 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0275 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0275Mark01]; decide +kernel

theorem checkedPart2Row0275Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0275 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0275 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0275Mark02]; decide +kernel

theorem checkedPart2Row0275Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0275 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0275 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0275Mark03]; decide +kernel

theorem checkedPart2Row0275Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0275 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0275 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0275Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0275 : indexedFinalGate seedPart2Row0275 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0275) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0275Mark00, checkedPart2Row0275Mark01, checkedPart2Row0275Mark02, checkedPart2Row0275Mark03, checkedPart2Row0275Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0275

theorem checkedPart2Row0276Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0276 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0276 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0276Mark00]; decide +kernel

theorem checkedPart2Row0276Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0276 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0276 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0276Mark01]; decide +kernel

theorem checkedPart2Row0276Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0276 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0276 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0276Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0276 : indexedFinalGate seedPart2Row0276 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0276) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0276Mark00, checkedPart2Row0276Mark01, checkedPart2Row0276Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0276

theorem checkedPart2Row0277Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0277 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0277 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0277Mark00]; decide +kernel

theorem checkedPart2Row0277Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0277 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0277 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0277Mark01]; decide +kernel

theorem checkedPart2Row0277Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0277 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0277 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0277Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0277 : indexedFinalGate seedPart2Row0277 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0277) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0277Mark00, checkedPart2Row0277Mark01, checkedPart2Row0277Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0277

theorem checkedPart2Row0278Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0278 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0278 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0278Mark00]; decide +kernel

theorem checkedPart2Row0278Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0278 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0278 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0278Mark01]; decide +kernel

theorem checkedPart2Row0278Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0278 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0278 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0278Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0278 : indexedFinalGate seedPart2Row0278 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0278) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0278Mark00, checkedPart2Row0278Mark01, checkedPart2Row0278Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0278

theorem checkedPart2Row0279Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0279 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0279 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0279Mark00]; decide +kernel

theorem checkedPart2Row0279Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0279 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0279 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0279Mark01]; decide +kernel

theorem checkedPart2Row0279Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0279 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0279 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0279Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0279 : indexedFinalGate seedPart2Row0279 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0279) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0279Mark00, checkedPart2Row0279Mark01, checkedPart2Row0279Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0279

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
