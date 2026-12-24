module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0288To0296
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0288Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0288 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0288 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0288Mark00]; decide +kernel

theorem checkedPart1Row0288Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0288 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0288 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0288Mark01]; decide +kernel

theorem checkedPart1Row0288Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0288 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0288 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0288Mark02]; decide +kernel

theorem checkedPart1Row0288Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0288 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0288 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0288Mark03]; decide +kernel

theorem checkedPart1Row0288Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0288 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0288 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0288Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0288 : indexedFinalGate seedPart1Row0288 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0288) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0288Mark00, checkedPart1Row0288Mark01, checkedPart1Row0288Mark02, checkedPart1Row0288Mark03, checkedPart1Row0288Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0288

theorem checkedPart1Row0289Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0289 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0289 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0289Mark00]; decide +kernel

theorem checkedPart1Row0289Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0289 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0289 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0289Mark01]; decide +kernel

theorem checkedPart1Row0289Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0289 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0289 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0289Mark02]; decide +kernel

theorem checkedPart1Row0289Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0289 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0289 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0289Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0289 : indexedFinalGate seedPart1Row0289 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0289) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0289Mark00, checkedPart1Row0289Mark01, checkedPart1Row0289Mark02, checkedPart1Row0289Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0289

theorem checkedPart1Row0290Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0290 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0290 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0290Mark00]; decide +kernel

theorem checkedPart1Row0290Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0290 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0290 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0290Mark01]; decide +kernel

theorem checkedPart1Row0290Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0290 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0290 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0290Mark02]; decide +kernel

theorem checkedPart1Row0290Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0290 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0290 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0290Mark03]; decide +kernel

theorem checkedPart1Row0290Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0290 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0290 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0290Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0290 : indexedFinalGate seedPart1Row0290 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0290) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0290Mark00, checkedPart1Row0290Mark01, checkedPart1Row0290Mark02, checkedPart1Row0290Mark03, checkedPart1Row0290Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0290

theorem checkedPart1Row0291Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0291 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0291 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0291Mark00]; decide +kernel

theorem checkedPart1Row0291Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0291 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0291 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0291Mark01]; decide +kernel

theorem checkedPart1Row0291Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0291 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0291 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0291Mark02]; decide +kernel

theorem checkedPart1Row0291Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0291 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0291 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0291Mark03]; decide +kernel

theorem checkedPart1Row0291Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0291 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0291 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0291Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0291 : indexedFinalGate seedPart1Row0291 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0291) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0291Mark00, checkedPart1Row0291Mark01, checkedPart1Row0291Mark02, checkedPart1Row0291Mark03, checkedPart1Row0291Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0291

theorem checkedPart1Row0292Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0292 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0292 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0292Mark00]; decide +kernel

theorem checkedPart1Row0292Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0292 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0292 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0292Mark01]; decide +kernel

theorem checkedPart1Row0292Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0292 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0292 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0292Mark02]; decide +kernel

theorem checkedPart1Row0292Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0292 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0292 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0292Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0292 : indexedFinalGate seedPart1Row0292 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0292) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0292Mark00, checkedPart1Row0292Mark01, checkedPart1Row0292Mark02, checkedPart1Row0292Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0292

theorem checkedPart1Row0293Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0293 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0293 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0293Mark00]; decide +kernel

theorem checkedPart1Row0293Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0293 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0293 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0293Mark01]; decide +kernel

theorem checkedPart1Row0293Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0293 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0293 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0293Mark02]; decide +kernel

theorem checkedPart1Row0293Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0293 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0293 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0293Mark03]; decide +kernel

theorem checkedPart1Row0293Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0293 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0293 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0293Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0293 : indexedFinalGate seedPart1Row0293 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0293) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0293Mark00, checkedPart1Row0293Mark01, checkedPart1Row0293Mark02, checkedPart1Row0293Mark03, checkedPart1Row0293Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0293

theorem checkedPart1Row0294Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0294 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0294 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0294Mark00]; decide +kernel

theorem checkedPart1Row0294Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0294 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0294 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0294Mark01]; decide +kernel

theorem checkedPart1Row0294Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0294 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0294 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0294Mark02]; decide +kernel

theorem checkedPart1Row0294Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0294 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0294 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0294Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0294 : indexedFinalGate seedPart1Row0294 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0294) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0294Mark00, checkedPart1Row0294Mark01, checkedPart1Row0294Mark02, checkedPart1Row0294Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0294

theorem checkedPart1Row0295Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0295 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0295 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0295Mark00]; decide +kernel

theorem checkedPart1Row0295Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0295 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0295 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0295Mark01]; decide +kernel

theorem checkedPart1Row0295Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0295 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0295 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0295Mark02]; decide +kernel

theorem checkedPart1Row0295Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0295 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0295 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0295Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0295 : indexedFinalGate seedPart1Row0295 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0295) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0295Mark00, checkedPart1Row0295Mark01, checkedPart1Row0295Mark02, checkedPart1Row0295Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0295

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
