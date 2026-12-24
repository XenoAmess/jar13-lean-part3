module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0416To0424
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0416Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0416 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0416 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0416Mark00]; decide +kernel

theorem checkedPart2Row0416Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0416 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0416 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0416Mark01]; decide +kernel

theorem checkedPart2Row0416Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0416 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0416 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0416Mark02]; decide +kernel

theorem checkedPart2Row0416Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0416 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0416 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0416Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0416 : indexedFinalGate seedPart2Row0416 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0416) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0416Mark00, checkedPart2Row0416Mark01, checkedPart2Row0416Mark02, checkedPart2Row0416Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0416

theorem checkedPart2Row0417Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0417 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0417 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0417Mark00]; decide +kernel

theorem checkedPart2Row0417Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0417 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0417 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0417Mark01]; decide +kernel

theorem checkedPart2Row0417Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0417 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0417 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0417Mark02]; decide +kernel

theorem checkedPart2Row0417Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0417 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0417 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0417Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0417 : indexedFinalGate seedPart2Row0417 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0417) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0417Mark00, checkedPart2Row0417Mark01, checkedPart2Row0417Mark02, checkedPart2Row0417Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0417

theorem checkedPart2Row0418Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0418 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0418 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0418Mark00]; decide +kernel

theorem checkedPart2Row0418Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0418 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0418 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0418Mark01]; decide +kernel

theorem checkedPart2Row0418Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0418 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0418 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0418Mark02]; decide +kernel

theorem checkedPart2Row0418Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0418 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0418 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0418Mark03]; decide +kernel

theorem checkedPart2Row0418Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0418 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0418 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0418Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0418 : indexedFinalGate seedPart2Row0418 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0418) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0418Mark00, checkedPart2Row0418Mark01, checkedPart2Row0418Mark02, checkedPart2Row0418Mark03, checkedPart2Row0418Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0418

theorem checkedPart2Row0419Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0419 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0419 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0419Mark00]; decide +kernel

theorem checkedPart2Row0419Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0419 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0419 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0419Mark01]; decide +kernel

theorem checkedPart2Row0419Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0419 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0419 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0419Mark02]; decide +kernel

theorem checkedPart2Row0419Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0419 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0419 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0419Mark03]; decide +kernel

theorem checkedPart2Row0419Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0419 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0419 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0419Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0419 : indexedFinalGate seedPart2Row0419 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0419) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0419Mark00, checkedPart2Row0419Mark01, checkedPart2Row0419Mark02, checkedPart2Row0419Mark03, checkedPart2Row0419Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0419

theorem checkedPart2Row0420Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0420 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0420 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0420Mark00]; decide +kernel

theorem checkedPart2Row0420Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0420 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0420 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0420Mark01]; decide +kernel

theorem checkedPart2Row0420Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0420 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0420 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0420Mark02]; decide +kernel

theorem checkedPart2Row0420Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0420 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0420 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0420Mark03]; decide +kernel

theorem checkedPart2Row0420Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0420 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0420 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0420Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0420 : indexedFinalGate seedPart2Row0420 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0420) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0420Mark00, checkedPart2Row0420Mark01, checkedPart2Row0420Mark02, checkedPart2Row0420Mark03, checkedPart2Row0420Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0420

theorem checkedPart2Row0421Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0421 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0421 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0421Mark00]; decide +kernel

theorem checkedPart2Row0421Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0421 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0421 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0421Mark01]; decide +kernel

theorem checkedPart2Row0421Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0421 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0421 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0421Mark02]; decide +kernel

theorem checkedPart2Row0421Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0421 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0421 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0421Mark03]; decide +kernel

theorem checkedPart2Row0421Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0421 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0421 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0421Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0421 : indexedFinalGate seedPart2Row0421 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0421) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0421Mark00, checkedPart2Row0421Mark01, checkedPart2Row0421Mark02, checkedPart2Row0421Mark03, checkedPart2Row0421Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0421

theorem checkedPart2Row0422Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0422 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0422 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0422Mark01]; decide +kernel

theorem checkedPart2Row0422Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0422 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0422 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0422Mark02]; decide +kernel

theorem checkedPart2Row0422Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0422 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0422 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0422Mark03]; decide +kernel

theorem checkedPart2Row0422Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0422 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0422 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0422Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0422 : indexedFinalGate seedPart2Row0422 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0422) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0422Mark01, checkedPart2Row0422Mark02, checkedPart2Row0422Mark03, checkedPart2Row0422Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0422

theorem checkedPart2Row0423Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0423 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0423 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0423Mark00]; decide +kernel

theorem checkedPart2Row0423Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0423 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0423 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0423Mark01]; decide +kernel

theorem checkedPart2Row0423Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0423 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0423 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0423Mark02]; decide +kernel

theorem checkedPart2Row0423Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0423 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0423 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0423Mark03]; decide +kernel

theorem checkedPart2Row0423Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0423 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0423 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0423Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0423 : indexedFinalGate seedPart2Row0423 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0423) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0423Mark00, checkedPart2Row0423Mark01, checkedPart2Row0423Mark02, checkedPart2Row0423Mark03, checkedPart2Row0423Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0423

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
