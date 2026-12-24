module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0704To0712
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0704Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0704 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0704 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0704Mark00]; decide +kernel

theorem checkedPart2Row0704Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0704 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0704 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0704Mark01]; decide +kernel

theorem checkedPart2Row0704Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0704 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0704 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0704Mark02]; decide +kernel

theorem checkedPart2Row0704Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0704 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0704 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0704Mark03]; decide +kernel

theorem checkedPart2Row0704Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0704 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0704 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0704Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0704 : indexedFinalGate seedPart2Row0704 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0704) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0704Mark00, checkedPart2Row0704Mark01, checkedPart2Row0704Mark02, checkedPart2Row0704Mark03, checkedPart2Row0704Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0704

theorem checkedPart2Row0705Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0705 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0705 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0705Mark00]; decide +kernel

theorem checkedPart2Row0705Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0705 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0705 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0705Mark01]; decide +kernel

theorem checkedPart2Row0705Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0705 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0705 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0705Mark02]; decide +kernel

theorem checkedPart2Row0705Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0705 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0705 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0705Mark03]; decide +kernel

theorem checkedPart2Row0705Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0705 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0705 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0705Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0705 : indexedFinalGate seedPart2Row0705 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0705) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0705Mark00, checkedPart2Row0705Mark01, checkedPart2Row0705Mark02, checkedPart2Row0705Mark03, checkedPart2Row0705Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0705

theorem checkedPart2Row0706Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0706 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0706 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0706Mark00]; decide +kernel

theorem checkedPart2Row0706Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0706 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0706 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0706Mark01]; decide +kernel

theorem checkedPart2Row0706Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0706 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0706 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0706Mark02]; decide +kernel

theorem checkedPart2Row0706Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0706 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0706 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0706Mark03]; decide +kernel

theorem checkedPart2Row0706Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0706 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0706 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0706Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0706 : indexedFinalGate seedPart2Row0706 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0706) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0706Mark00, checkedPart2Row0706Mark01, checkedPart2Row0706Mark02, checkedPart2Row0706Mark03, checkedPart2Row0706Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0706

theorem checkedPart2Row0707Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0707 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0707 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0707Mark00]; decide +kernel

theorem checkedPart2Row0707Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0707 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0707 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0707Mark01]; decide +kernel

theorem checkedPart2Row0707Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0707 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0707 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0707Mark02]; decide +kernel

theorem checkedPart2Row0707Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0707 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0707 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0707Mark03]; decide +kernel

theorem checkedPart2Row0707Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0707 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0707 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0707Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0707 : indexedFinalGate seedPart2Row0707 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0707) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0707Mark00, checkedPart2Row0707Mark01, checkedPart2Row0707Mark02, checkedPart2Row0707Mark03, checkedPart2Row0707Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0707

theorem checkedPart2Row0708Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0708 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0708 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0708Mark01]; decide +kernel

theorem checkedPart2Row0708Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0708 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0708 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0708Mark02]; decide +kernel

theorem checkedPart2Row0708Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0708 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0708 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0708Mark03]; decide +kernel

theorem checkedPart2Row0708Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0708 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0708 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0708Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0708 : indexedFinalGate seedPart2Row0708 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0708) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0708Mark01, checkedPart2Row0708Mark02, checkedPart2Row0708Mark03, checkedPart2Row0708Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0708

theorem checkedPart2Row0709Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0709 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0709 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0709Mark00]; decide +kernel

theorem checkedPart2Row0709Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0709 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0709 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0709Mark01]; decide +kernel

theorem checkedPart2Row0709Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0709 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0709 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0709Mark02]; decide +kernel

theorem checkedPart2Row0709Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0709 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0709 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0709Mark03]; decide +kernel

theorem checkedPart2Row0709Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0709 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0709 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0709Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0709 : indexedFinalGate seedPart2Row0709 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0709) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0709Mark00, checkedPart2Row0709Mark01, checkedPart2Row0709Mark02, checkedPart2Row0709Mark03, checkedPart2Row0709Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0709

theorem checkedPart2Row0710Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0710 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0710 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0710Mark00]; decide +kernel

theorem checkedPart2Row0710Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0710 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0710 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0710Mark01]; decide +kernel

theorem checkedPart2Row0710Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0710 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0710 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0710Mark02]; decide +kernel

theorem checkedPart2Row0710Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0710 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0710 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0710Mark03]; decide +kernel

theorem checkedPart2Row0710Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0710 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0710 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0710Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0710 : indexedFinalGate seedPart2Row0710 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0710) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0710Mark00, checkedPart2Row0710Mark01, checkedPart2Row0710Mark02, checkedPart2Row0710Mark03, checkedPart2Row0710Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0710

theorem checkedPart2Row0711Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0711 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0711 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0711Mark00]; decide +kernel

theorem checkedPart2Row0711Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0711 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0711 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0711Mark01]; decide +kernel

theorem checkedPart2Row0711Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0711 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0711 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0711Mark02]; decide +kernel

theorem checkedPart2Row0711Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0711 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0711 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0711Mark03]; decide +kernel

theorem checkedPart2Row0711Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0711 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0711 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0711Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0711 : indexedFinalGate seedPart2Row0711 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0711) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0711Mark00, checkedPart2Row0711Mark01, checkedPart2Row0711Mark02, checkedPart2Row0711Mark03, checkedPart2Row0711Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0711

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
