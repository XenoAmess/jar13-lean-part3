module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0432To0440
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0432Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0432 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0432 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0432Mark00]; decide +kernel

theorem checkedPart1Row0432Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0432 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0432 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0432Mark01]; decide +kernel

theorem checkedPart1Row0432Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0432 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0432 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0432Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0432 : indexedFinalGate seedPart1Row0432 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0432) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0432Mark00, checkedPart1Row0432Mark01, checkedPart1Row0432Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0432

theorem checkedPart1Row0433Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0433 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0433 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0433Mark00]; decide +kernel

theorem checkedPart1Row0433Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0433 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0433 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0433Mark01]; decide +kernel

theorem checkedPart1Row0433Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0433 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0433 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0433Mark02]; decide +kernel

theorem checkedPart1Row0433Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0433 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0433 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0433Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0433 : indexedFinalGate seedPart1Row0433 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0433) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0433Mark00, checkedPart1Row0433Mark01, checkedPart1Row0433Mark02, checkedPart1Row0433Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0433

theorem checkedPart1Row0434Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0434 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0434 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0434Mark00]; decide +kernel

theorem checkedPart1Row0434Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0434 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0434 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0434Mark01]; decide +kernel

theorem checkedPart1Row0434Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0434 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0434 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0434Mark02]; decide +kernel

theorem checkedPart1Row0434Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0434 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0434 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0434Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0434 : indexedFinalGate seedPart1Row0434 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0434) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0434Mark00, checkedPart1Row0434Mark01, checkedPart1Row0434Mark02, checkedPart1Row0434Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0434

theorem checkedPart1Row0435Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0435 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0435 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0435Mark00]; decide +kernel

theorem checkedPart1Row0435Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0435 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0435 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0435Mark01]; decide +kernel

theorem checkedPart1Row0435Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0435 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0435 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0435Mark02]; decide +kernel

theorem checkedPart1Row0435Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0435 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0435 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0435Mark03]; decide +kernel

theorem checkedPart1Row0435Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0435 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0435 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0435Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0435 : indexedFinalGate seedPart1Row0435 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0435) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0435Mark00, checkedPart1Row0435Mark01, checkedPart1Row0435Mark02, checkedPart1Row0435Mark03, checkedPart1Row0435Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0435

theorem checkedPart1Row0436Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0436 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0436 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0436Mark00]; decide +kernel

theorem checkedPart1Row0436Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0436 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0436 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0436Mark01]; decide +kernel

theorem checkedPart1Row0436Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0436 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0436 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0436Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0436 : indexedFinalGate seedPart1Row0436 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0436) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0436Mark00, checkedPart1Row0436Mark01, checkedPart1Row0436Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0436

theorem checkedPart1Row0437Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0437 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0437 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0437Mark00]; decide +kernel

theorem checkedPart1Row0437Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0437 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0437 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0437Mark01]; decide +kernel

theorem checkedPart1Row0437Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0437 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0437 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0437Mark02]; decide +kernel

theorem checkedPart1Row0437Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0437 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0437 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0437Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0437 : indexedFinalGate seedPart1Row0437 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0437) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0437Mark00, checkedPart1Row0437Mark01, checkedPart1Row0437Mark02, checkedPart1Row0437Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0437

theorem checkedPart1Row0438Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0438 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0438 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0438Mark00]; decide +kernel

theorem checkedPart1Row0438Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0438 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0438 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0438Mark01]; decide +kernel

theorem checkedPart1Row0438Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0438 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0438 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0438Mark02]; decide +kernel

theorem checkedPart1Row0438Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0438 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0438 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0438Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0438 : indexedFinalGate seedPart1Row0438 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0438) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0438Mark00, checkedPart1Row0438Mark01, checkedPart1Row0438Mark02, checkedPart1Row0438Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0438

theorem checkedPart1Row0439Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0439 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0439 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0439Mark00]; decide +kernel

theorem checkedPart1Row0439Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0439 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0439 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0439Mark01]; decide +kernel

theorem checkedPart1Row0439Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0439 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0439 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0439Mark02]; decide +kernel

theorem checkedPart1Row0439Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0439 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0439 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0439Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0439 : indexedFinalGate seedPart1Row0439 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0439) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0439Mark00, checkedPart1Row0439Mark01, checkedPart1Row0439Mark02, checkedPart1Row0439Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0439

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
