module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0880To0888
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0880Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0880 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0880 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0880Mark00]; decide +kernel

theorem checkedPart2Row0880Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0880 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0880 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0880Mark01]; decide +kernel

theorem checkedPart2Row0880Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0880 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0880 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0880Mark02]; decide +kernel

theorem checkedPart2Row0880Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0880 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0880 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0880Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0880 : indexedFinalGate seedPart2Row0880 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0880) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0880Mark00, checkedPart2Row0880Mark01, checkedPart2Row0880Mark02, checkedPart2Row0880Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0880

theorem checkedPart2Row0881Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0881 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0881 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0881Mark00]; decide +kernel

theorem checkedPart2Row0881Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0881 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0881 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0881Mark01]; decide +kernel

theorem checkedPart2Row0881Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0881 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0881 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0881Mark02]; decide +kernel

theorem checkedPart2Row0881Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0881 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0881 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0881Mark03]; decide +kernel

theorem checkedPart2Row0881Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0881 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0881 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0881Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0881 : indexedFinalGate seedPart2Row0881 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0881) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0881Mark00, checkedPart2Row0881Mark01, checkedPart2Row0881Mark02, checkedPart2Row0881Mark03, checkedPart2Row0881Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0881

theorem checkedPart2Row0882Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0882 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0882 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0882Mark00]; decide +kernel

theorem checkedPart2Row0882Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0882 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0882 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0882Mark01]; decide +kernel

theorem checkedPart2Row0882Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0882 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0882 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0882Mark02]; decide +kernel

theorem checkedPart2Row0882Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0882 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0882 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0882Mark03]; decide +kernel

theorem checkedPart2Row0882Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0882 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0882 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0882Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0882 : indexedFinalGate seedPart2Row0882 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0882) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0882Mark00, checkedPart2Row0882Mark01, checkedPart2Row0882Mark02, checkedPart2Row0882Mark03, checkedPart2Row0882Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0882

theorem checkedPart2Row0883Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0883 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0883 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0883Mark00]; decide +kernel

theorem checkedPart2Row0883Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0883 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0883 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0883Mark01]; decide +kernel

theorem checkedPart2Row0883Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0883 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0883 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0883Mark02]; decide +kernel

theorem checkedPart2Row0883Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0883 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0883 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0883Mark03]; decide +kernel

theorem checkedPart2Row0883Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0883 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0883 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0883Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0883 : indexedFinalGate seedPart2Row0883 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0883) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0883Mark00, checkedPart2Row0883Mark01, checkedPart2Row0883Mark02, checkedPart2Row0883Mark03, checkedPart2Row0883Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0883

theorem checkedPart2Row0884Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0884 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0884 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0884Mark00]; decide +kernel

theorem checkedPart2Row0884Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0884 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0884 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0884Mark01]; decide +kernel

theorem checkedPart2Row0884Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0884 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0884 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0884Mark02]; decide +kernel

theorem checkedPart2Row0884Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0884 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0884 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0884Mark03]; decide +kernel

theorem checkedPart2Row0884Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0884 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0884 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0884Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0884 : indexedFinalGate seedPart2Row0884 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0884) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0884Mark00, checkedPart2Row0884Mark01, checkedPart2Row0884Mark02, checkedPart2Row0884Mark03, checkedPart2Row0884Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0884

theorem checkedPart2Row0885Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0885 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0885 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0885Mark00]; decide +kernel

theorem checkedPart2Row0885Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0885 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0885 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0885Mark01]; decide +kernel

theorem checkedPart2Row0885Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0885 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0885 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0885Mark02]; decide +kernel

theorem checkedPart2Row0885Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0885 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0885 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0885Mark03]; decide +kernel

theorem checkedPart2Row0885Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0885 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0885 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0885Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0885 : indexedFinalGate seedPart2Row0885 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0885) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0885Mark00, checkedPart2Row0885Mark01, checkedPart2Row0885Mark02, checkedPart2Row0885Mark03, checkedPart2Row0885Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0885

theorem checkedPart2Row0886Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0886 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0886 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0886Mark00]; decide +kernel

theorem checkedPart2Row0886Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0886 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0886 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0886Mark01]; decide +kernel

theorem checkedPart2Row0886Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0886 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0886 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0886Mark02]; decide +kernel

theorem checkedPart2Row0886Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0886 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0886 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0886Mark03]; decide +kernel

theorem checkedPart2Row0886Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0886 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0886 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0886Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0886 : indexedFinalGate seedPart2Row0886 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0886) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0886Mark00, checkedPart2Row0886Mark01, checkedPart2Row0886Mark02, checkedPart2Row0886Mark03, checkedPart2Row0886Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0886

theorem checkedPart2Row0887Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0887 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0887 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0887Mark00]; decide +kernel

theorem checkedPart2Row0887Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0887 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0887 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0887Mark01]; decide +kernel

theorem checkedPart2Row0887Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0887 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0887 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0887Mark02]; decide +kernel

theorem checkedPart2Row0887Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0887 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0887 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0887Mark03]; decide +kernel

theorem checkedPart2Row0887Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0887 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0887 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0887Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0887 : indexedFinalGate seedPart2Row0887 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0887) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0887Mark00, checkedPart2Row0887Mark01, checkedPart2Row0887Mark02, checkedPart2Row0887Mark03, checkedPart2Row0887Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0887

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
