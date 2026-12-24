module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0904To0912
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0904Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0904 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0904 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0904Mark00]; decide +kernel

theorem checkedPart2Row0904Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0904 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0904 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0904Mark01]; decide +kernel

theorem checkedPart2Row0904Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0904 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0904 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0904Mark02]; decide +kernel

theorem checkedPart2Row0904Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0904 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0904 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0904Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0904 : indexedFinalGate seedPart2Row0904 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0904) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0904Mark00, checkedPart2Row0904Mark01, checkedPart2Row0904Mark02, checkedPart2Row0904Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0904

theorem checkedPart2Row0905Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0905 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0905 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0905Mark00]; decide +kernel

theorem checkedPart2Row0905Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0905 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0905 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0905Mark01]; decide +kernel

theorem checkedPart2Row0905Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0905 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0905 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0905Mark02]; decide +kernel

theorem checkedPart2Row0905Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0905 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0905 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0905Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0905 : indexedFinalGate seedPart2Row0905 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0905) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0905Mark00, checkedPart2Row0905Mark01, checkedPart2Row0905Mark02, checkedPart2Row0905Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0905

theorem checkedPart2Row0906Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0906 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0906 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0906Mark00]; decide +kernel

theorem checkedPart2Row0906Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0906 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0906 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0906Mark01]; decide +kernel

theorem checkedPart2Row0906Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0906 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0906 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0906Mark02]; decide +kernel

theorem checkedPart2Row0906Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0906 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0906 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0906Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0906 : indexedFinalGate seedPart2Row0906 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0906) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0906Mark00, checkedPart2Row0906Mark01, checkedPart2Row0906Mark02, checkedPart2Row0906Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0906

theorem checkedPart2Row0907Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0907 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0907 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0907Mark00]; decide +kernel

theorem checkedPart2Row0907Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0907 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0907 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0907Mark01]; decide +kernel

theorem checkedPart2Row0907Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0907 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0907 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0907Mark02]; decide +kernel

theorem checkedPart2Row0907Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0907 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0907 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0907Mark03]; decide +kernel

theorem checkedPart2Row0907Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0907 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0907 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0907Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0907 : indexedFinalGate seedPart2Row0907 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0907) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0907Mark00, checkedPart2Row0907Mark01, checkedPart2Row0907Mark02, checkedPart2Row0907Mark03, checkedPart2Row0907Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0907

theorem checkedPart2Row0908Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0908 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0908 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0908Mark00]; decide +kernel

theorem checkedPart2Row0908Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0908 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0908 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0908Mark01]; decide +kernel

theorem checkedPart2Row0908Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0908 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0908 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0908Mark02]; decide +kernel

theorem checkedPart2Row0908Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0908 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0908 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0908Mark03]; decide +kernel

theorem checkedPart2Row0908Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0908 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0908 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0908Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0908 : indexedFinalGate seedPart2Row0908 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0908) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0908Mark00, checkedPart2Row0908Mark01, checkedPart2Row0908Mark02, checkedPart2Row0908Mark03, checkedPart2Row0908Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0908

theorem checkedPart2Row0909Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0909 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0909 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0909Mark00]; decide +kernel

theorem checkedPart2Row0909Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0909 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0909 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0909Mark01]; decide +kernel

theorem checkedPart2Row0909Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0909 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0909 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0909Mark02]; decide +kernel

theorem checkedPart2Row0909Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0909 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0909 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0909Mark03]; decide +kernel

theorem checkedPart2Row0909Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0909 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0909 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0909Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0909 : indexedFinalGate seedPart2Row0909 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0909) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0909Mark00, checkedPart2Row0909Mark01, checkedPart2Row0909Mark02, checkedPart2Row0909Mark03, checkedPart2Row0909Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0909

theorem checkedPart2Row0910Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0910 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0910 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0910Mark00]; decide +kernel

theorem checkedPart2Row0910Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0910 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0910 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0910Mark01]; decide +kernel

theorem checkedPart2Row0910Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0910 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0910 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0910Mark02]; decide +kernel

theorem checkedPart2Row0910Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0910 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0910 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0910Mark03]; decide +kernel

theorem checkedPart2Row0910Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0910 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0910 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0910Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0910 : indexedFinalGate seedPart2Row0910 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0910) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0910Mark00, checkedPart2Row0910Mark01, checkedPart2Row0910Mark02, checkedPart2Row0910Mark03, checkedPart2Row0910Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0910

theorem checkedPart2Row0911Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0911 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0911 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0911Mark00]; decide +kernel

theorem checkedPart2Row0911Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0911 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0911 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0911Mark01]; decide +kernel

theorem checkedPart2Row0911Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0911 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0911 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0911Mark02]; decide +kernel

theorem checkedPart2Row0911Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0911 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0911 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0911Mark03]; decide +kernel

theorem checkedPart2Row0911Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0911 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0911 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0911Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0911 : indexedFinalGate seedPart2Row0911 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0911) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0911Mark00, checkedPart2Row0911Mark01, checkedPart2Row0911Mark02, checkedPart2Row0911Mark03, checkedPart2Row0911Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0911

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
