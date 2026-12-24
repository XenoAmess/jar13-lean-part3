module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0464To0472
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0464Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0464 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0464 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0464Mark00]; decide +kernel

theorem checkedPart1Row0464Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0464 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0464 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0464Mark01]; decide +kernel

theorem checkedPart1Row0464Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0464 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0464 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0464Mark02]; decide +kernel

theorem checkedPart1Row0464Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0464 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0464 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0464Mark03]; decide +kernel

theorem checkedPart1Row0464Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0464 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0464 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0464Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0464 : indexedFinalGate seedPart1Row0464 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0464) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0464Mark00, checkedPart1Row0464Mark01, checkedPart1Row0464Mark02, checkedPart1Row0464Mark03, checkedPart1Row0464Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0464

theorem checkedPart1Row0465Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0465 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0465 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0465Mark00]; decide +kernel

theorem checkedPart1Row0465Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0465 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0465 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0465Mark01]; decide +kernel

theorem checkedPart1Row0465Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0465 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0465 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0465Mark02]; decide +kernel

theorem checkedPart1Row0465Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0465 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0465 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0465Mark03]; decide +kernel

theorem checkedPart1Row0465Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0465 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0465 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0465Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0465 : indexedFinalGate seedPart1Row0465 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0465) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0465Mark00, checkedPart1Row0465Mark01, checkedPart1Row0465Mark02, checkedPart1Row0465Mark03, checkedPart1Row0465Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0465

theorem checkedPart1Row0466Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0466 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0466 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0466Mark00]; decide +kernel

theorem checkedPart1Row0466Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0466 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0466 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0466Mark01]; decide +kernel

theorem checkedPart1Row0466Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0466 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0466 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0466Mark02]; decide +kernel

theorem checkedPart1Row0466Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0466 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0466 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0466Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0466 : indexedFinalGate seedPart1Row0466 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0466) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0466Mark00, checkedPart1Row0466Mark01, checkedPart1Row0466Mark02, checkedPart1Row0466Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0466

theorem checkedPart1Row0467Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0467 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0467 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0467Mark00]; decide +kernel

theorem checkedPart1Row0467Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0467 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0467 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0467Mark01]; decide +kernel

theorem checkedPart1Row0467Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0467 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0467 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0467Mark02]; decide +kernel

theorem checkedPart1Row0467Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0467 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0467 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0467Mark03]; decide +kernel

theorem checkedPart1Row0467Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0467 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0467 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0467Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0467 : indexedFinalGate seedPart1Row0467 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0467) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0467Mark00, checkedPart1Row0467Mark01, checkedPart1Row0467Mark02, checkedPart1Row0467Mark03, checkedPart1Row0467Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0467

theorem checkedPart1Row0468Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0468 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0468 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0468Mark00]; decide +kernel

theorem checkedPart1Row0468Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0468 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0468 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0468Mark01]; decide +kernel

theorem checkedPart1Row0468Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0468 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0468 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0468Mark02]; decide +kernel

theorem checkedPart1Row0468Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0468 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0468 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0468Mark03]; decide +kernel

theorem checkedPart1Row0468Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0468 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0468 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0468Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0468 : indexedFinalGate seedPart1Row0468 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0468) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0468Mark00, checkedPart1Row0468Mark01, checkedPart1Row0468Mark02, checkedPart1Row0468Mark03, checkedPart1Row0468Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0468

theorem checkedPart1Row0469Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0469 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0469 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0469Mark00]; decide +kernel

theorem checkedPart1Row0469Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0469 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0469 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0469Mark01]; decide +kernel

theorem checkedPart1Row0469Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0469 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0469 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0469Mark02]; decide +kernel

theorem checkedPart1Row0469Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0469 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0469 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0469Mark03]; decide +kernel

theorem checkedPart1Row0469Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0469 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0469 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0469Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0469 : indexedFinalGate seedPart1Row0469 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0469) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0469Mark00, checkedPart1Row0469Mark01, checkedPart1Row0469Mark02, checkedPart1Row0469Mark03, checkedPart1Row0469Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0469

theorem checkedPart1Row0470Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0470 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0470 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0470Mark00]; decide +kernel

theorem checkedPart1Row0470Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0470 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0470 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0470Mark01]; decide +kernel

theorem checkedPart1Row0470Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0470 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0470 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0470Mark02]; decide +kernel

theorem checkedPart1Row0470Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0470 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0470 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0470Mark03]; decide +kernel

theorem checkedPart1Row0470Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0470 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0470 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0470Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0470 : indexedFinalGate seedPart1Row0470 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0470) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0470Mark00, checkedPart1Row0470Mark01, checkedPart1Row0470Mark02, checkedPart1Row0470Mark03, checkedPart1Row0470Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0470

theorem checkedPart1Row0471Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0471 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0471 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0471Mark00]; decide +kernel

theorem checkedPart1Row0471Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0471 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0471 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0471Mark01]; decide +kernel

theorem checkedPart1Row0471Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0471 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0471 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0471Mark02]; decide +kernel

theorem checkedPart1Row0471Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0471 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0471 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0471Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0471 : indexedFinalGate seedPart1Row0471 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0471) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0471Mark00, checkedPart1Row0471Mark01, checkedPart1Row0471Mark02, checkedPart1Row0471Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0471

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
