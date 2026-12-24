module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0376To0384
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0376Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0376 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0376 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0376Mark00]; decide +kernel

theorem checkedPart1Row0376Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0376 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0376 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0376Mark01]; decide +kernel

theorem checkedPart1Row0376Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0376 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0376 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0376Mark02]; decide +kernel

theorem checkedPart1Row0376Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0376 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0376 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0376Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0376 : indexedFinalGate seedPart1Row0376 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0376) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0376Mark00, checkedPart1Row0376Mark01, checkedPart1Row0376Mark02, checkedPart1Row0376Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0376

theorem checkedPart1Row0377Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0377 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0377 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0377Mark00]; decide +kernel

theorem checkedPart1Row0377Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0377 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0377 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0377Mark01]; decide +kernel

theorem checkedPart1Row0377Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0377 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0377 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0377Mark02]; decide +kernel

theorem checkedPart1Row0377Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0377 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0377 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0377Mark03]; decide +kernel

theorem checkedPart1Row0377Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0377 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0377 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0377Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0377 : indexedFinalGate seedPart1Row0377 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0377) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0377Mark00, checkedPart1Row0377Mark01, checkedPart1Row0377Mark02, checkedPart1Row0377Mark03, checkedPart1Row0377Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0377

theorem checkedPart1Row0378Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0378 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0378 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0378Mark00]; decide +kernel

theorem checkedPart1Row0378Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0378 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0378 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0378Mark01]; decide +kernel

theorem checkedPart1Row0378Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0378 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0378 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0378Mark02]; decide +kernel

theorem checkedPart1Row0378Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0378 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0378 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0378Mark03]; decide +kernel

theorem checkedPart1Row0378Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0378 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0378 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0378Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0378 : indexedFinalGate seedPart1Row0378 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0378) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0378Mark00, checkedPart1Row0378Mark01, checkedPart1Row0378Mark02, checkedPart1Row0378Mark03, checkedPart1Row0378Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0378

theorem checkedPart1Row0379Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0379 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0379 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0379Mark00]; decide +kernel

theorem checkedPart1Row0379Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0379 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0379 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0379Mark01]; decide +kernel

theorem checkedPart1Row0379Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0379 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0379 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0379Mark02]; decide +kernel

theorem checkedPart1Row0379Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0379 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0379 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0379Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0379 : indexedFinalGate seedPart1Row0379 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0379) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0379Mark00, checkedPart1Row0379Mark01, checkedPart1Row0379Mark02, checkedPart1Row0379Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0379

theorem checkedPart1Row0380Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0380 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0380 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0380Mark00]; decide +kernel

theorem checkedPart1Row0380Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0380 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0380 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0380Mark01]; decide +kernel

theorem checkedPart1Row0380Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0380 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0380 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0380Mark02]; decide +kernel

theorem checkedPart1Row0380Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0380 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0380 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0380Mark03]; decide +kernel

theorem checkedPart1Row0380Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0380 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0380 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0380Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0380 : indexedFinalGate seedPart1Row0380 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0380) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0380Mark00, checkedPart1Row0380Mark01, checkedPart1Row0380Mark02, checkedPart1Row0380Mark03, checkedPart1Row0380Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0380

theorem checkedPart1Row0381Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0381 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0381 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0381Mark00]; decide +kernel

theorem checkedPart1Row0381Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0381 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0381 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0381Mark01]; decide +kernel

theorem checkedPart1Row0381Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0381 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0381 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0381Mark02]; decide +kernel

theorem checkedPart1Row0381Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0381 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0381 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0381Mark03]; decide +kernel

theorem checkedPart1Row0381Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0381 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0381 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0381Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0381 : indexedFinalGate seedPart1Row0381 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0381) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0381Mark00, checkedPart1Row0381Mark01, checkedPart1Row0381Mark02, checkedPart1Row0381Mark03, checkedPart1Row0381Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0381

theorem checkedPart1Row0382Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0382 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0382 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0382Mark00]; decide +kernel

theorem checkedPart1Row0382Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0382 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0382 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0382Mark01]; decide +kernel

theorem checkedPart1Row0382Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0382 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0382 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0382Mark02]; decide +kernel

theorem checkedPart1Row0382Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0382 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0382 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0382Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0382 : indexedFinalGate seedPart1Row0382 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0382) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0382Mark00, checkedPart1Row0382Mark01, checkedPart1Row0382Mark02, checkedPart1Row0382Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0382

theorem checkedPart1Row0383Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0383 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0383 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0383Mark00]; decide +kernel

theorem checkedPart1Row0383Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0383 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0383 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0383Mark01]; decide +kernel

theorem checkedPart1Row0383Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0383 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0383 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0383Mark02]; decide +kernel

theorem checkedPart1Row0383Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0383 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0383 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0383Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0383 : indexedFinalGate seedPart1Row0383 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0383) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0383Mark00, checkedPart1Row0383Mark01, checkedPart1Row0383Mark02, checkedPart1Row0383Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0383

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
