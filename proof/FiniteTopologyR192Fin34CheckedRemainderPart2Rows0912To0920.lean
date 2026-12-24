module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0912To0920
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0912Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0912 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0912 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0912Mark00]; decide +kernel

theorem checkedPart2Row0912Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0912 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0912 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0912Mark01]; decide +kernel

theorem checkedPart2Row0912Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0912 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0912 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0912Mark02]; decide +kernel

theorem checkedPart2Row0912Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0912 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0912 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0912Mark03]; decide +kernel

theorem checkedPart2Row0912Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0912 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0912 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0912Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0912 : indexedFinalGate seedPart2Row0912 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0912) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0912Mark00, checkedPart2Row0912Mark01, checkedPart2Row0912Mark02, checkedPart2Row0912Mark03, checkedPart2Row0912Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0912

theorem checkedPart2Row0913Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0913 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0913 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0913Mark00]; decide +kernel

theorem checkedPart2Row0913Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0913 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0913 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0913Mark01]; decide +kernel

theorem checkedPart2Row0913Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0913 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0913 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0913Mark02]; decide +kernel

theorem checkedPart2Row0913Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0913 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0913 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0913Mark03]; decide +kernel

theorem checkedPart2Row0913Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0913 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0913 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0913Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0913 : indexedFinalGate seedPart2Row0913 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0913) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0913Mark00, checkedPart2Row0913Mark01, checkedPart2Row0913Mark02, checkedPart2Row0913Mark03, checkedPart2Row0913Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0913

theorem checkedPart2Row0914Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0914 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0914 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0914Mark00]; decide +kernel

theorem checkedPart2Row0914Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0914 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0914 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0914Mark01]; decide +kernel

theorem checkedPart2Row0914Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0914 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0914 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0914Mark02]; decide +kernel

theorem checkedPart2Row0914Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0914 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0914 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0914Mark03]; decide +kernel

theorem checkedPart2Row0914Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0914 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0914 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0914Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0914 : indexedFinalGate seedPart2Row0914 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0914) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0914Mark00, checkedPart2Row0914Mark01, checkedPart2Row0914Mark02, checkedPart2Row0914Mark03, checkedPart2Row0914Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0914

theorem checkedPart2Row0915Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0915 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0915 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0915Mark00]; decide +kernel

theorem checkedPart2Row0915Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0915 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0915 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0915Mark01]; decide +kernel

theorem checkedPart2Row0915Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0915 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0915 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0915Mark02]; decide +kernel

theorem checkedPart2Row0915Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0915 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0915 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0915Mark03]; decide +kernel

theorem checkedPart2Row0915Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0915 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0915 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0915Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0915 : indexedFinalGate seedPart2Row0915 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0915) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0915Mark00, checkedPart2Row0915Mark01, checkedPart2Row0915Mark02, checkedPart2Row0915Mark03, checkedPart2Row0915Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0915

theorem checkedPart2Row0916Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0916 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0916 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0916Mark00]; decide +kernel

theorem checkedPart2Row0916Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0916 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0916 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0916Mark01]; decide +kernel

theorem checkedPart2Row0916Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0916 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0916 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0916Mark02]; decide +kernel

theorem checkedPart2Row0916Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0916 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0916 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0916Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0916 : indexedFinalGate seedPart2Row0916 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0916) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0916Mark00, checkedPart2Row0916Mark01, checkedPart2Row0916Mark02, checkedPart2Row0916Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0916

theorem checkedPart2Row0917Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0917 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0917 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0917Mark00]; decide +kernel

theorem checkedPart2Row0917Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0917 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0917 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0917Mark01]; decide +kernel

theorem checkedPart2Row0917Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0917 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0917 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0917Mark02]; decide +kernel

theorem checkedPart2Row0917Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0917 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0917 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0917Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0917 : indexedFinalGate seedPart2Row0917 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0917) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0917Mark00, checkedPart2Row0917Mark01, checkedPart2Row0917Mark02, checkedPart2Row0917Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0917

theorem checkedPart2Row0918Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0918 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0918 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0918Mark00]; decide +kernel

theorem checkedPart2Row0918Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0918 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0918 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0918Mark01]; decide +kernel

theorem checkedPart2Row0918Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0918 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0918 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0918Mark02]; decide +kernel

theorem checkedPart2Row0918Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0918 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0918 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0918Mark03]; decide +kernel

theorem checkedPart2Row0918Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0918 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0918 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0918Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0918 : indexedFinalGate seedPart2Row0918 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0918) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0918Mark00, checkedPart2Row0918Mark01, checkedPart2Row0918Mark02, checkedPart2Row0918Mark03, checkedPart2Row0918Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0918

theorem checkedPart2Row0919Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0919 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0919 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0919Mark00]; decide +kernel

theorem checkedPart2Row0919Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0919 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0919 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0919Mark01]; decide +kernel

theorem checkedPart2Row0919Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0919 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0919 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0919Mark02]; decide +kernel

theorem checkedPart2Row0919Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0919 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0919 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0919Mark03]; decide +kernel

theorem checkedPart2Row0919Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0919 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0919 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0919Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0919 : indexedFinalGate seedPart2Row0919 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0919) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0919Mark00, checkedPart2Row0919Mark01, checkedPart2Row0919Mark02, checkedPart2Row0919Mark03, checkedPart2Row0919Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0919

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
