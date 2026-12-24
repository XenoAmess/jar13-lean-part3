module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0432To0440
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0432Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0432 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0432 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0432Mark00]; decide +kernel

theorem checkedPart2Row0432Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0432 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0432 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0432Mark01]; decide +kernel

theorem checkedPart2Row0432Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0432 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0432 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0432Mark02]; decide +kernel

theorem checkedPart2Row0432Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0432 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0432 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0432Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0432 : indexedFinalGate seedPart2Row0432 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0432) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0432Mark00, checkedPart2Row0432Mark01, checkedPart2Row0432Mark02, checkedPart2Row0432Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0432

theorem checkedPart2Row0433Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0433 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0433 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0433Mark00]; decide +kernel

theorem checkedPart2Row0433Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0433 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0433 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0433Mark01]; decide +kernel

theorem checkedPart2Row0433Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0433 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0433 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0433Mark02]; decide +kernel

theorem checkedPart2Row0433Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0433 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0433 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0433Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0433 : indexedFinalGate seedPart2Row0433 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0433) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0433Mark00, checkedPart2Row0433Mark01, checkedPart2Row0433Mark02, checkedPart2Row0433Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0433

theorem checkedPart2Row0434Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0434 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0434 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0434Mark00]; decide +kernel

theorem checkedPart2Row0434Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0434 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0434 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0434Mark01]; decide +kernel

theorem checkedPart2Row0434Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0434 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0434 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0434Mark02]; decide +kernel

theorem checkedPart2Row0434Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0434 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0434 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0434Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0434 : indexedFinalGate seedPart2Row0434 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0434) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0434Mark00, checkedPart2Row0434Mark01, checkedPart2Row0434Mark02, checkedPart2Row0434Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0434

theorem checkedPart2Row0435Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0435 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0435 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0435Mark00]; decide +kernel

theorem checkedPart2Row0435Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0435 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0435 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0435Mark01]; decide +kernel

theorem checkedPart2Row0435Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0435 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0435 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0435Mark02]; decide +kernel

theorem checkedPart2Row0435Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0435 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0435 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0435Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0435 : indexedFinalGate seedPart2Row0435 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0435) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0435Mark00, checkedPart2Row0435Mark01, checkedPart2Row0435Mark02, checkedPart2Row0435Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0435

theorem checkedPart2Row0436Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0436 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0436 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0436Mark00]; decide +kernel

theorem checkedPart2Row0436Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0436 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0436 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0436Mark01]; decide +kernel

theorem checkedPart2Row0436Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0436 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0436 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0436Mark02]; decide +kernel

theorem checkedPart2Row0436Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0436 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0436 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0436Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0436 : indexedFinalGate seedPart2Row0436 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0436) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0436Mark00, checkedPart2Row0436Mark01, checkedPart2Row0436Mark02, checkedPart2Row0436Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0436

theorem checkedPart2Row0437Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0437 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0437 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0437Mark00]; decide +kernel

theorem checkedPart2Row0437Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0437 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0437 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0437Mark01]; decide +kernel

theorem checkedPart2Row0437Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0437 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0437 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0437Mark02]; decide +kernel

theorem checkedPart2Row0437Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0437 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0437 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0437Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0437 : indexedFinalGate seedPart2Row0437 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0437) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0437Mark00, checkedPart2Row0437Mark01, checkedPart2Row0437Mark02, checkedPart2Row0437Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0437

theorem checkedPart2Row0438Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0438 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0438 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0438Mark00]; decide +kernel

theorem checkedPart2Row0438Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0438 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0438 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0438Mark01]; decide +kernel

theorem checkedPart2Row0438Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0438 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0438 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0438Mark02]; decide +kernel

theorem checkedPart2Row0438Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0438 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0438 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0438Mark03]; decide +kernel

theorem checkedPart2Row0438Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0438 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0438 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0438Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0438 : indexedFinalGate seedPart2Row0438 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0438) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0438Mark00, checkedPart2Row0438Mark01, checkedPart2Row0438Mark02, checkedPart2Row0438Mark03, checkedPart2Row0438Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0438

theorem checkedPart2Row0439Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0439 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0439 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0439Mark00]; decide +kernel

theorem checkedPart2Row0439Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0439 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0439 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0439Mark01]; decide +kernel

theorem checkedPart2Row0439Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0439 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0439 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0439Mark02]; decide +kernel

theorem checkedPart2Row0439Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0439 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0439 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0439Mark03]; decide +kernel

theorem checkedPart2Row0439Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0439 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0439 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0439Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0439 : indexedFinalGate seedPart2Row0439 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0439) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0439Mark00, checkedPart2Row0439Mark01, checkedPart2Row0439Mark02, checkedPart2Row0439Mark03, checkedPart2Row0439Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0439

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
