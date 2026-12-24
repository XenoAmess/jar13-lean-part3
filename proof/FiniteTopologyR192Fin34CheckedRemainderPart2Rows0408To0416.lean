module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0408To0416
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0408Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0408 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0408 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0408Mark00]; decide +kernel

theorem checkedPart2Row0408Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0408 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0408 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0408Mark01]; decide +kernel

theorem checkedPart2Row0408Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0408 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0408 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0408Mark02]; decide +kernel

theorem checkedPart2Row0408Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0408 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0408 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0408Mark03]; decide +kernel

theorem checkedPart2Row0408Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0408 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0408 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0408Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0408 : indexedFinalGate seedPart2Row0408 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0408) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0408Mark00, checkedPart2Row0408Mark01, checkedPart2Row0408Mark02, checkedPart2Row0408Mark03, checkedPart2Row0408Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0408

theorem checkedPart2Row0409Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0409 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0409 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0409Mark00]; decide +kernel

theorem checkedPart2Row0409Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0409 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0409 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0409Mark01]; decide +kernel

theorem checkedPart2Row0409Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0409 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0409 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0409Mark02]; decide +kernel

theorem checkedPart2Row0409Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0409 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0409 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0409Mark03]; decide +kernel

theorem checkedPart2Row0409Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0409 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0409 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0409Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0409 : indexedFinalGate seedPart2Row0409 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0409) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0409Mark00, checkedPart2Row0409Mark01, checkedPart2Row0409Mark02, checkedPart2Row0409Mark03, checkedPart2Row0409Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0409

theorem checkedPart2Row0410Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0410 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0410 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0410Mark00]; decide +kernel

theorem checkedPart2Row0410Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0410 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0410 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0410Mark01]; decide +kernel

theorem checkedPart2Row0410Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0410 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0410 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0410Mark02]; decide +kernel

theorem checkedPart2Row0410Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0410 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0410 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0410Mark03]; decide +kernel

theorem checkedPart2Row0410Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0410 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0410 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0410Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0410 : indexedFinalGate seedPart2Row0410 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0410) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0410Mark00, checkedPart2Row0410Mark01, checkedPart2Row0410Mark02, checkedPart2Row0410Mark03, checkedPart2Row0410Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0410

theorem checkedPart2Row0411Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0411 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0411 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0411Mark00]; decide +kernel

theorem checkedPart2Row0411Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0411 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0411 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0411Mark01]; decide +kernel

theorem checkedPart2Row0411Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0411 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0411 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0411Mark02]; decide +kernel

theorem checkedPart2Row0411Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0411 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0411 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0411Mark03]; decide +kernel

theorem checkedPart2Row0411Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0411 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0411 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0411Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0411 : indexedFinalGate seedPart2Row0411 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0411) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0411Mark00, checkedPart2Row0411Mark01, checkedPart2Row0411Mark02, checkedPart2Row0411Mark03, checkedPart2Row0411Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0411

theorem checkedPart2Row0412Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0412 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0412 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0412Mark00]; decide +kernel

theorem checkedPart2Row0412Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0412 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0412 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0412Mark01]; decide +kernel

theorem checkedPart2Row0412Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0412 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0412 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0412Mark02]; decide +kernel

theorem checkedPart2Row0412Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0412 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0412 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0412Mark03]; decide +kernel

theorem checkedPart2Row0412Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0412 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0412 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0412Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0412 : indexedFinalGate seedPart2Row0412 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0412) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0412Mark00, checkedPart2Row0412Mark01, checkedPart2Row0412Mark02, checkedPart2Row0412Mark03, checkedPart2Row0412Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0412

theorem checkedPart2Row0413Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0413 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0413 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0413Mark00]; decide +kernel

theorem checkedPart2Row0413Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0413 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0413 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0413Mark01]; decide +kernel

theorem checkedPart2Row0413Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0413 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0413 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0413Mark02]; decide +kernel

theorem checkedPart2Row0413Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0413 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0413 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0413Mark03]; decide +kernel

theorem checkedPart2Row0413Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0413 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0413 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0413Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0413 : indexedFinalGate seedPart2Row0413 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0413) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0413Mark00, checkedPart2Row0413Mark01, checkedPart2Row0413Mark02, checkedPart2Row0413Mark03, checkedPart2Row0413Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0413

theorem checkedPart2Row0414Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0414 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0414 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0414Mark00]; decide +kernel

theorem checkedPart2Row0414Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0414 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0414 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0414Mark01]; decide +kernel

theorem checkedPart2Row0414Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0414 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0414 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0414Mark02]; decide +kernel

theorem checkedPart2Row0414Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0414 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0414 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0414Mark03]; decide +kernel

theorem checkedPart2Row0414Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0414 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0414 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0414Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0414 : indexedFinalGate seedPart2Row0414 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0414) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0414Mark00, checkedPart2Row0414Mark01, checkedPart2Row0414Mark02, checkedPart2Row0414Mark03, checkedPart2Row0414Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0414

theorem checkedPart2Row0415Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0415 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0415 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0415Mark00]; decide +kernel

theorem checkedPart2Row0415Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0415 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0415 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0415Mark01]; decide +kernel

theorem checkedPart2Row0415Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0415 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0415 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0415Mark02]; decide +kernel

theorem checkedPart2Row0415Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0415 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0415 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0415Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0415 : indexedFinalGate seedPart2Row0415 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0415) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0415Mark00, checkedPart2Row0415Mark01, checkedPart2Row0415Mark02, checkedPart2Row0415Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0415

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
