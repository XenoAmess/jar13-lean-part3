module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0288To0296
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0288Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0288 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0288 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0288Mark00]; decide +kernel

theorem checkedPart2Row0288Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0288 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0288 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0288Mark01]; decide +kernel

theorem checkedPart2Row0288Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0288 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0288 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0288Mark02]; decide +kernel

theorem checkedPart2Row0288Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0288 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0288 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0288Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0288 : indexedFinalGate seedPart2Row0288 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0288) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0288Mark00, checkedPart2Row0288Mark01, checkedPart2Row0288Mark02, checkedPart2Row0288Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0288

theorem checkedPart2Row0289Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0289 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0289 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0289Mark00]; decide +kernel

theorem checkedPart2Row0289Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0289 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0289 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0289Mark01]; decide +kernel

theorem checkedPart2Row0289Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0289 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0289 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0289Mark02]; decide +kernel

theorem checkedPart2Row0289Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0289 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0289 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0289Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0289 : indexedFinalGate seedPart2Row0289 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0289) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0289Mark00, checkedPart2Row0289Mark01, checkedPart2Row0289Mark02, checkedPart2Row0289Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0289

theorem checkedPart2Row0290Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0290 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0290 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0290Mark00]; decide +kernel

theorem checkedPart2Row0290Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0290 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0290 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0290Mark01]; decide +kernel

theorem checkedPart2Row0290Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0290 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0290 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0290Mark02]; decide +kernel

theorem checkedPart2Row0290Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0290 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0290 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0290Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0290 : indexedFinalGate seedPart2Row0290 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0290) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0290Mark00, checkedPart2Row0290Mark01, checkedPart2Row0290Mark02, checkedPart2Row0290Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0290

theorem checkedPart2Row0291Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0291 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0291 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0291Mark00]; decide +kernel

theorem checkedPart2Row0291Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0291 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0291 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0291Mark01]; decide +kernel

theorem checkedPart2Row0291Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0291 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0291 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0291Mark02]; decide +kernel

theorem checkedPart2Row0291Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0291 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0291 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0291Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0291 : indexedFinalGate seedPart2Row0291 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0291) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0291Mark00, checkedPart2Row0291Mark01, checkedPart2Row0291Mark02, checkedPart2Row0291Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0291

theorem checkedPart2Row0292Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0292 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0292 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0292Mark00]; decide +kernel

theorem checkedPart2Row0292Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0292 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0292 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0292Mark01]; decide +kernel

theorem checkedPart2Row0292Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0292 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0292 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0292Mark02]; decide +kernel

theorem checkedPart2Row0292Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0292 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0292 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0292Mark03]; decide +kernel

theorem checkedPart2Row0292Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0292 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0292 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0292Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0292 : indexedFinalGate seedPart2Row0292 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0292) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0292Mark00, checkedPart2Row0292Mark01, checkedPart2Row0292Mark02, checkedPart2Row0292Mark03, checkedPart2Row0292Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0292

theorem checkedPart2Row0293Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0293 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0293 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0293Mark00]; decide +kernel

theorem checkedPart2Row0293Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0293 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0293 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0293Mark01]; decide +kernel

theorem checkedPart2Row0293Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0293 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0293 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0293Mark02]; decide +kernel

theorem checkedPart2Row0293Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0293 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0293 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0293Mark03]; decide +kernel

theorem checkedPart2Row0293Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0293 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0293 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0293Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0293 : indexedFinalGate seedPart2Row0293 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0293) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0293Mark00, checkedPart2Row0293Mark01, checkedPart2Row0293Mark02, checkedPart2Row0293Mark03, checkedPart2Row0293Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0293

theorem checkedPart2Row0294Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0294 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0294 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0294Mark00]; decide +kernel

theorem checkedPart2Row0294Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0294 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0294 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0294Mark01]; decide +kernel

theorem checkedPart2Row0294Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0294 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0294 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0294Mark02]; decide +kernel

theorem checkedPart2Row0294Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0294 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0294 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0294Mark03]; decide +kernel

theorem checkedPart2Row0294Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0294 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0294 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0294Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0294 : indexedFinalGate seedPart2Row0294 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0294) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0294Mark00, checkedPart2Row0294Mark01, checkedPart2Row0294Mark02, checkedPart2Row0294Mark03, checkedPart2Row0294Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0294

theorem checkedPart2Row0295Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0295 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0295 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0295Mark00]; decide +kernel

theorem checkedPart2Row0295Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0295 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0295 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0295Mark01]; decide +kernel

theorem checkedPart2Row0295Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0295 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0295 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0295Mark02]; decide +kernel

theorem checkedPart2Row0295Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0295 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0295 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0295Mark03]; decide +kernel

theorem checkedPart2Row0295Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0295 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0295 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0295Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0295 : indexedFinalGate seedPart2Row0295 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0295) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0295Mark00, checkedPart2Row0295Mark01, checkedPart2Row0295Mark02, checkedPart2Row0295Mark03, checkedPart2Row0295Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0295

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
