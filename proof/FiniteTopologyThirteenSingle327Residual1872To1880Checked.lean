module

public import FiniteTopologyThirteenSingle327Residual1872To1880Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1872Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1872 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1872 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1872Mark00]
  decide +kernel

theorem checkedPart2Row1872Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1872 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1872 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1872Mark01]
  decide +kernel

theorem checkedPart2Row1872Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1872 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1872 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1872Mark02]
  decide +kernel

theorem checkedPart2Row1872Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1872 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1872 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1872Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1872 : indexedFinalGate seedPart2Row1872 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1872) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1872Mark00, checkedPart2Row1872Mark01, checkedPart2Row1872Mark02, checkedPart2Row1872Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1872

theorem checkedPart2Row1873Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1873 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1873 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1873Mark00]
  decide +kernel

theorem checkedPart2Row1873Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1873 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1873 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1873Mark01]
  decide +kernel

theorem checkedPart2Row1873Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1873 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1873 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1873Mark02]
  decide +kernel

theorem checkedPart2Row1873Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1873 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1873 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1873Mark03]
  decide +kernel

theorem checkedPart2Row1873Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1873 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1873 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1873Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1873 : indexedFinalGate seedPart2Row1873 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1873) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1873Mark00, checkedPart2Row1873Mark01, checkedPart2Row1873Mark02, checkedPart2Row1873Mark03, checkedPart2Row1873Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1873

theorem checkedPart2Row1874Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1874 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1874 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1874Mark00]
  decide +kernel

theorem checkedPart2Row1874Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1874 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1874 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1874Mark01]
  decide +kernel

theorem checkedPart2Row1874Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1874 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1874 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1874Mark02]
  decide +kernel

theorem checkedPart2Row1874Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1874 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1874 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1874Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1874 : indexedFinalGate seedPart2Row1874 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1874) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1874Mark00, checkedPart2Row1874Mark01, checkedPart2Row1874Mark02, checkedPart2Row1874Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1874

theorem checkedPart2Row1875Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1875 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1875 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1875Mark00]
  decide +kernel

theorem checkedPart2Row1875Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1875 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1875 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1875Mark01]
  decide +kernel

theorem checkedPart2Row1875Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1875 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1875 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1875Mark02]
  decide +kernel

theorem checkedPart2Row1875Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1875 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1875 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1875Mark03]
  decide +kernel

theorem checkedPart2Row1875Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1875 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1875 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1875Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1875 : indexedFinalGate seedPart2Row1875 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1875) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1875Mark00, checkedPart2Row1875Mark01, checkedPart2Row1875Mark02, checkedPart2Row1875Mark03, checkedPart2Row1875Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1875

theorem checkedPart2Row1876Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1876 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1876 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1876Mark00]
  decide +kernel

theorem checkedPart2Row1876Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1876 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1876 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1876Mark01]
  decide +kernel

theorem checkedPart2Row1876Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1876 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1876 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1876Mark02]
  decide +kernel

theorem checkedPart2Row1876Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1876 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1876 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1876Mark03]
  decide +kernel

theorem checkedPart2Row1876Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1876 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1876 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1876Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1876 : indexedFinalGate seedPart2Row1876 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1876) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1876Mark00, checkedPart2Row1876Mark01, checkedPart2Row1876Mark02, checkedPart2Row1876Mark03, checkedPart2Row1876Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1876

theorem checkedPart2Row1877Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1877 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1877 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1877Mark00]
  decide +kernel

theorem checkedPart2Row1877Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1877 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1877 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1877Mark01]
  decide +kernel

theorem checkedPart2Row1877Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1877 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1877 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1877Mark02]
  decide +kernel

theorem checkedPart2Row1877Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1877 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1877 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1877Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1877 : indexedFinalGate seedPart2Row1877 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1877) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1877Mark00, checkedPart2Row1877Mark01, checkedPart2Row1877Mark02, checkedPart2Row1877Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1877

theorem checkedPart2Row1878Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1878 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1878 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1878Mark00]
  decide +kernel

theorem checkedPart2Row1878Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1878 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1878 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1878Mark01]
  decide +kernel

theorem checkedPart2Row1878Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1878 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1878 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1878Mark02]
  decide +kernel

theorem checkedPart2Row1878Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1878 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1878 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1878Mark03]
  decide +kernel

theorem checkedPart2Row1878Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1878 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1878 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1878Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1878 : indexedFinalGate seedPart2Row1878 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1878) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1878Mark00, checkedPart2Row1878Mark01, checkedPart2Row1878Mark02, checkedPart2Row1878Mark03, checkedPart2Row1878Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1878

theorem checkedPart2Row1879Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1879 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1879 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1879Mark00]
  decide +kernel

theorem checkedPart2Row1879Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1879 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1879 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1879Mark01]
  decide +kernel

theorem checkedPart2Row1879Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1879 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1879 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1879Mark02]
  decide +kernel

theorem checkedPart2Row1879Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1879 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1879 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1879Mark03]
  decide +kernel

theorem checkedPart2Row1879Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1879 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1879 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1879Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1879 : indexedFinalGate seedPart2Row1879 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1879) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1879Mark00, checkedPart2Row1879Mark01, checkedPart2Row1879Mark02, checkedPart2Row1879Mark03, checkedPart2Row1879Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1879

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
