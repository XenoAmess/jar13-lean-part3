module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0060To0064
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0060Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0060 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0060 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0060Mark00]; decide +kernel

theorem checkedPart1Row0060Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0060 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0060 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0060Mark01]; decide +kernel

theorem checkedPart1Row0060Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0060 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0060 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0060Mark02]; decide +kernel

theorem checkedPart1Row0060Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0060 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0060 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0060Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0060 : indexedFinalGate seedPart1Row0060 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0060) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0060Mark00, checkedPart1Row0060Mark01, checkedPart1Row0060Mark02, checkedPart1Row0060Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0060

theorem checkedPart1Row0061Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0061 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0061 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0061Mark00]; decide +kernel

theorem checkedPart1Row0061Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0061 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0061 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0061Mark01]; decide +kernel

theorem checkedPart1Row0061Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0061 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0061 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0061Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0061 : indexedFinalGate seedPart1Row0061 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0061) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0061Mark00, checkedPart1Row0061Mark01, checkedPart1Row0061Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0061

theorem checkedPart1Row0062Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0062 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0062 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0062Mark00]; decide +kernel

theorem checkedPart1Row0062Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0062 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0062 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0062Mark01]; decide +kernel

theorem checkedPart1Row0062Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0062 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0062 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0062Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0062 : indexedFinalGate seedPart1Row0062 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0062) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0062Mark00, checkedPart1Row0062Mark01, checkedPart1Row0062Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0062

theorem checkedPart1Row0063Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0063 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0063 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0063Mark00]; decide +kernel

theorem checkedPart1Row0063Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0063 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0063 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0063Mark01]; decide +kernel

theorem checkedPart1Row0063Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0063 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0063 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0063Mark02]; decide +kernel

theorem checkedPart1Row0063Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0063 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0063 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0063Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0063 : indexedFinalGate seedPart1Row0063 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0063) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0063Mark00, checkedPart1Row0063Mark01, checkedPart1Row0063Mark02, checkedPart1Row0063Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0063

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
