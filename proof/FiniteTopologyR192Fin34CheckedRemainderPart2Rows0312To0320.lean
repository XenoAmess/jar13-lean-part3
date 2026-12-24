module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0312To0320
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0312Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0312 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0312 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0312Mark00]; decide +kernel

theorem checkedPart2Row0312Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0312 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0312 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0312Mark01]; decide +kernel

theorem checkedPart2Row0312Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0312 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0312 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0312Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0312 : indexedFinalGate seedPart2Row0312 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0312) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0312Mark00, checkedPart2Row0312Mark01, checkedPart2Row0312Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0312

theorem checkedPart2Row0313Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0313 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0313 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0313Mark00]; decide +kernel

theorem checkedPart2Row0313Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0313 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0313 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0313Mark01]; decide +kernel

theorem checkedPart2Row0313Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0313 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0313 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0313Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0313 : indexedFinalGate seedPart2Row0313 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0313) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0313Mark00, checkedPart2Row0313Mark01, checkedPart2Row0313Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0313

theorem checkedPart2Row0314Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0314 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0314 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0314Mark00]; decide +kernel

theorem checkedPart2Row0314Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0314 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0314 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0314Mark01]; decide +kernel

theorem checkedPart2Row0314Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0314 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0314 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0314Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0314 : indexedFinalGate seedPart2Row0314 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0314) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0314Mark00, checkedPart2Row0314Mark01, checkedPart2Row0314Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0314

theorem checkedPart2Row0315Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0315 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0315 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0315Mark00]; decide +kernel

theorem checkedPart2Row0315Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0315 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0315 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0315Mark01]; decide +kernel

theorem checkedPart2Row0315Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0315 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0315 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0315Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0315 : indexedFinalGate seedPart2Row0315 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0315) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0315Mark00, checkedPart2Row0315Mark01, checkedPart2Row0315Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0315

theorem checkedPart2Row0316Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0316 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0316 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0316Mark00]; decide +kernel

theorem checkedPart2Row0316Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0316 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0316 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0316Mark01]; decide +kernel

theorem checkedPart2Row0316Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0316 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0316 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0316Mark02]; decide +kernel

theorem checkedPart2Row0316Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0316 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0316 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0316Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0316 : indexedFinalGate seedPart2Row0316 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0316) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0316Mark00, checkedPart2Row0316Mark01, checkedPart2Row0316Mark02, checkedPart2Row0316Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0316

theorem checkedPart2Row0317Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0317 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0317 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0317Mark00]; decide +kernel

theorem checkedPart2Row0317Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0317 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0317 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0317Mark01]; decide +kernel

theorem checkedPart2Row0317Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0317 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0317 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0317Mark02]; decide +kernel

theorem checkedPart2Row0317Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0317 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0317 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0317Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0317 : indexedFinalGate seedPart2Row0317 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0317) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0317Mark00, checkedPart2Row0317Mark01, checkedPart2Row0317Mark02, checkedPart2Row0317Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0317

theorem checkedPart2Row0318Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0318 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0318 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0318Mark00]; decide +kernel

theorem checkedPart2Row0318Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0318 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0318 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0318Mark01]; decide +kernel

theorem checkedPart2Row0318Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0318 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0318 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0318Mark02]; decide +kernel

theorem checkedPart2Row0318Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0318 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0318 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0318Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0318 : indexedFinalGate seedPart2Row0318 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0318) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0318Mark00, checkedPart2Row0318Mark01, checkedPart2Row0318Mark02, checkedPart2Row0318Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0318

theorem checkedPart2Row0319Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0319 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0319 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0319Mark00]; decide +kernel

theorem checkedPart2Row0319Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0319 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0319 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0319Mark01]; decide +kernel

theorem checkedPart2Row0319Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0319 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0319 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0319Mark02]; decide +kernel

theorem checkedPart2Row0319Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0319 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0319 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0319Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0319 : indexedFinalGate seedPart2Row0319 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0319) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0319Mark00, checkedPart2Row0319Mark01, checkedPart2Row0319Mark02, checkedPart2Row0319Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0319

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
