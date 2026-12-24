module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0028To0036
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0028Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0028 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0028 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0028Mark00]; decide +kernel

theorem checkedPart1Row0028Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0028 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0028 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0028Mark01]; decide +kernel

theorem checkedPart1Row0028Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0028 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0028 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0028Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0028 : indexedFinalGate seedPart1Row0028 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0028) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0028Mark00, checkedPart1Row0028Mark01, checkedPart1Row0028Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0028

theorem checkedPart1Row0029Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0029 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0029 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0029Mark00]; decide +kernel

theorem checkedPart1Row0029Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0029 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0029 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0029Mark01]; decide +kernel

theorem checkedPart1Row0029Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0029 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0029 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0029Mark02]; decide +kernel

theorem checkedPart1Row0029Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0029 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0029 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0029Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0029 : indexedFinalGate seedPart1Row0029 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0029) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0029Mark00, checkedPart1Row0029Mark01, checkedPart1Row0029Mark02, checkedPart1Row0029Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0029

theorem checkedPart1Row0030Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0030 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0030 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0030Mark00]; decide +kernel

theorem checkedPart1Row0030Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0030 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0030 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0030Mark01]; decide +kernel

theorem checkedPart1Row0030Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0030 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0030 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0030Mark02]; decide +kernel

theorem checkedPart1Row0030Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0030 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0030 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0030Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0030 : indexedFinalGate seedPart1Row0030 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0030) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0030Mark00, checkedPart1Row0030Mark01, checkedPart1Row0030Mark02, checkedPart1Row0030Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0030

theorem checkedPart1Row0031Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0031 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0031 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0031Mark00]; decide +kernel

theorem checkedPart1Row0031Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0031 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0031 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0031Mark01]; decide +kernel

theorem checkedPart1Row0031Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0031 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0031 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0031Mark02]; decide +kernel

theorem checkedPart1Row0031Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0031 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0031 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0031Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0031 : indexedFinalGate seedPart1Row0031 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0031) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0031Mark00, checkedPart1Row0031Mark01, checkedPart1Row0031Mark02, checkedPart1Row0031Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0031

theorem checkedPart1Row0032Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0032 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0032 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0032Mark00]; decide +kernel

theorem checkedPart1Row0032Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0032 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0032 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0032Mark01]; decide +kernel

theorem checkedPart1Row0032Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0032 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0032 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0032Mark02]; decide +kernel

theorem checkedPart1Row0032Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0032 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0032 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0032Mark03]; decide +kernel

theorem checkedPart1Row0032Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0032 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0032 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0032Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0032 : indexedFinalGate seedPart1Row0032 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0032) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0032Mark00, checkedPart1Row0032Mark01, checkedPart1Row0032Mark02, checkedPart1Row0032Mark03, checkedPart1Row0032Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0032

theorem checkedPart1Row0033Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0033 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0033 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0033Mark00]; decide +kernel

theorem checkedPart1Row0033Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0033 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0033 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0033Mark01]; decide +kernel

theorem checkedPart1Row0033Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0033 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0033 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0033Mark02]; decide +kernel

theorem checkedPart1Row0033Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0033 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0033 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0033Mark03]; decide +kernel

theorem checkedPart1Row0033Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0033 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0033 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0033Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0033 : indexedFinalGate seedPart1Row0033 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0033) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0033Mark00, checkedPart1Row0033Mark01, checkedPart1Row0033Mark02, checkedPart1Row0033Mark03, checkedPart1Row0033Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0033

theorem checkedPart1Row0034Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0034 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0034 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0034Mark00]; decide +kernel

theorem checkedPart1Row0034Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0034 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0034 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0034Mark01]; decide +kernel

theorem checkedPart1Row0034Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0034 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0034 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0034Mark02]; decide +kernel

theorem checkedPart1Row0034Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0034 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0034 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0034Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0034 : indexedFinalGate seedPart1Row0034 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0034) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0034Mark00, checkedPart1Row0034Mark01, checkedPart1Row0034Mark02, checkedPart1Row0034Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0034

theorem checkedPart1Row0035Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0035 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0035 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0035Mark00]; decide +kernel

theorem checkedPart1Row0035Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0035 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0035 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0035Mark01]; decide +kernel

theorem checkedPart1Row0035Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0035 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0035 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0035Mark02]; decide +kernel

theorem checkedPart1Row0035Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0035 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0035 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0035Mark03]; decide +kernel

theorem checkedPart1Row0035Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0035 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0035 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0035Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0035 : indexedFinalGate seedPart1Row0035 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0035) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0035Mark00, checkedPart1Row0035Mark01, checkedPart1Row0035Mark02, checkedPart1Row0035Mark03, checkedPart1Row0035Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0035

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
