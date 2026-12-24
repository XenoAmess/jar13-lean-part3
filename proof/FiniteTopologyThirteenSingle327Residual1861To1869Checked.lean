module

public import FiniteTopologyThirteenSingle327Residual1861To1869Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1861Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1861 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1861 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1861Mark00]
  decide +kernel

theorem checkedPart2Row1861Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1861 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1861 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1861Mark01]
  decide +kernel

theorem checkedPart2Row1861Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1861 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1861 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1861Mark02]
  decide +kernel

theorem checkedPart2Row1861Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1861 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1861 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1861Mark03]
  decide +kernel

theorem checkedPart2Row1861Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1861 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1861 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1861Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1861 : indexedFinalGate seedPart2Row1861 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1861) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1861Mark00, checkedPart2Row1861Mark01, checkedPart2Row1861Mark02, checkedPart2Row1861Mark03, checkedPart2Row1861Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1861

theorem checkedPart2Row1862Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1862 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1862 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1862Mark00]
  decide +kernel

theorem checkedPart2Row1862Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1862 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1862 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1862Mark01]
  decide +kernel

theorem checkedPart2Row1862Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1862 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1862 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1862Mark02]
  decide +kernel

theorem checkedPart2Row1862Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1862 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1862 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1862Mark03]
  decide +kernel

theorem checkedPart2Row1862Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1862 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1862 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1862Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1862 : indexedFinalGate seedPart2Row1862 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1862) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1862Mark00, checkedPart2Row1862Mark01, checkedPart2Row1862Mark02, checkedPart2Row1862Mark03, checkedPart2Row1862Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1862

theorem checkedPart2Row1863Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1863 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1863 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1863Mark00]
  decide +kernel

theorem checkedPart2Row1863Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1863 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1863 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1863Mark01]
  decide +kernel

theorem checkedPart2Row1863Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1863 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1863 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1863Mark02]
  decide +kernel

theorem checkedPart2Row1863Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1863 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1863 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1863Mark03]
  decide +kernel

theorem checkedPart2Row1863Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1863 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1863 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1863Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1863 : indexedFinalGate seedPart2Row1863 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1863) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1863Mark00, checkedPart2Row1863Mark01, checkedPart2Row1863Mark02, checkedPart2Row1863Mark03, checkedPart2Row1863Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1863

theorem checkedPart2Row1864Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1864 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1864 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1864Mark00]
  decide +kernel

theorem checkedPart2Row1864Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1864 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1864 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1864Mark01]
  decide +kernel

theorem checkedPart2Row1864Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1864 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1864 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1864Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1864 : indexedFinalGate seedPart2Row1864 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1864) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1864Mark00, checkedPart2Row1864Mark01, checkedPart2Row1864Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1864

theorem checkedPart2Row1865Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1865 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1865 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1865Mark00]
  decide +kernel

theorem checkedPart2Row1865Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1865 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1865 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1865Mark01]
  decide +kernel

theorem checkedPart2Row1865Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1865 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1865 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1865Mark02]
  decide +kernel

theorem checkedPart2Row1865Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1865 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1865 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1865Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1865 : indexedFinalGate seedPart2Row1865 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1865) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1865Mark00, checkedPart2Row1865Mark01, checkedPart2Row1865Mark02, checkedPart2Row1865Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1865

theorem checkedPart2Row1866Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1866 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1866 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1866Mark00]
  decide +kernel

theorem checkedPart2Row1866Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1866 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1866 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1866Mark01]
  decide +kernel

theorem checkedPart2Row1866Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1866 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1866 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1866Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1866 : indexedFinalGate seedPart2Row1866 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1866) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1866Mark00, checkedPart2Row1866Mark01, checkedPart2Row1866Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1866

theorem checkedPart2Row1867Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1867 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1867 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1867Mark00]
  decide +kernel

theorem checkedPart2Row1867Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1867 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1867 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1867Mark01]
  decide +kernel

theorem checkedPart2Row1867Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1867 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1867 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1867Mark02]
  decide +kernel

theorem checkedPart2Row1867Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1867 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1867 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1867Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1867 : indexedFinalGate seedPart2Row1867 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1867) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1867Mark00, checkedPart2Row1867Mark01, checkedPart2Row1867Mark02, checkedPart2Row1867Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1867

theorem checkedPart2Row1868Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1868 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1868 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1868Mark00]
  decide +kernel

theorem checkedPart2Row1868Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1868 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1868 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1868Mark01]
  decide +kernel

theorem checkedPart2Row1868Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1868 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1868 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1868Mark02]
  decide +kernel

theorem checkedPart2Row1868Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1868 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1868 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1868Mark03]
  decide +kernel

theorem checkedPart2Row1868Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1868 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1868 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1868Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1868 : indexedFinalGate seedPart2Row1868 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1868) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1868Mark00, checkedPart2Row1868Mark01, checkedPart2Row1868Mark02, checkedPart2Row1868Mark03, checkedPart2Row1868Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1868

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
