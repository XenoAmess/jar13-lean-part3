module

public import FiniteTopologyThirteenSingle327Residual1880To1888Arithmetic
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1880Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1880 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1880 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1880Mark00]
  decide +kernel

theorem checkedPart2Row1880Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1880 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1880 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1880Mark01]
  decide +kernel

theorem checkedPart2Row1880Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1880 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1880 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1880Mark02]
  decide +kernel

theorem indexed_final_gate_part2_row_1880 : indexedFinalGate seedPart2Row1880 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1880) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1880Mark00, checkedPart2Row1880Mark01, checkedPart2Row1880Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1880

theorem checkedPart2Row1881Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1881 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1881 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1881Mark00]
  decide +kernel

theorem checkedPart2Row1881Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1881 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1881 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1881Mark01]
  decide +kernel

theorem checkedPart2Row1881Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1881 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1881 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1881Mark02]
  decide +kernel

theorem checkedPart2Row1881Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1881 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1881 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1881Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1881 : indexedFinalGate seedPart2Row1881 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1881) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1881Mark00, checkedPart2Row1881Mark01, checkedPart2Row1881Mark02, checkedPart2Row1881Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1881

theorem checkedPart2Row1882Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1882 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1882 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1882Mark00]
  decide +kernel

theorem checkedPart2Row1882Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1882 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1882 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1882Mark01]
  decide +kernel

theorem checkedPart2Row1882Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1882 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1882 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1882Mark02]
  decide +kernel

theorem checkedPart2Row1882Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1882 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1882 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1882Mark03]
  decide +kernel

theorem checkedPart2Row1882Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1882 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1882 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1882Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1882 : indexedFinalGate seedPart2Row1882 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1882) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1882Mark00, checkedPart2Row1882Mark01, checkedPart2Row1882Mark02, checkedPart2Row1882Mark03, checkedPart2Row1882Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1882

theorem checkedPart2Row1883Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1883 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1883 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1883Mark00]
  decide +kernel

theorem checkedPart2Row1883Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1883 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1883 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1883Mark01]
  decide +kernel

theorem checkedPart2Row1883Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1883 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1883 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1883Mark02]
  decide +kernel

theorem checkedPart2Row1883Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1883 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1883 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1883Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1883 : indexedFinalGate seedPart2Row1883 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1883) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1883Mark00, checkedPart2Row1883Mark01, checkedPart2Row1883Mark02, checkedPart2Row1883Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1883

theorem checkedPart2Row1884Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1884 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1884 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1884Mark00]
  decide +kernel

theorem checkedPart2Row1884Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1884 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1884 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1884Mark01]
  decide +kernel

theorem checkedPart2Row1884Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1884 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1884 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1884Mark02]
  decide +kernel

theorem checkedPart2Row1884Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1884 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1884 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1884Mark03]
  decide +kernel

theorem checkedPart2Row1884Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1884 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1884 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1884Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1884 : indexedFinalGate seedPart2Row1884 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1884) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1884Mark00, checkedPart2Row1884Mark01, checkedPart2Row1884Mark02, checkedPart2Row1884Mark03, checkedPart2Row1884Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1884

theorem checkedPart2Row1885Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1885 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1885 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1885Mark00]
  decide +kernel

theorem checkedPart2Row1885Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1885 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1885 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1885Mark01]
  decide +kernel

theorem checkedPart2Row1885Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1885 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1885 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1885Mark02]
  decide +kernel

theorem checkedPart2Row1885Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1885 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1885 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1885Mark03]
  decide +kernel

theorem checkedPart2Row1885Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1885 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1885 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1885Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1885 : indexedFinalGate seedPart2Row1885 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1885) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1885Mark00, checkedPart2Row1885Mark01, checkedPart2Row1885Mark02, checkedPart2Row1885Mark03, checkedPart2Row1885Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1885

theorem checkedPart2Row1886Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1886 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1886 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1886Mark00]
  decide +kernel

theorem checkedPart2Row1886Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1886 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1886 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1886Mark01]
  decide +kernel

theorem checkedPart2Row1886Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1886 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1886 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1886Mark02]
  decide +kernel

theorem checkedPart2Row1886Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1886 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1886 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1886Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1886 : indexedFinalGate seedPart2Row1886 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1886) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1886Mark00, checkedPart2Row1886Mark01, checkedPart2Row1886Mark02, checkedPart2Row1886Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1886

theorem checkedPart2Row1887Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1887 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1887 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1887Mark00]
  decide +kernel

theorem checkedPart2Row1887Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1887 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1887 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1887Mark01]
  decide +kernel

theorem checkedPart2Row1887Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1887 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1887 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1887Mark02]
  decide +kernel

theorem checkedPart2Row1887Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1887 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1887 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1887Mark03]
  decide +kernel

theorem checkedPart2Row1887Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1887 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1887 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1887Mark04]
  decide +kernel

theorem indexed_final_gate_part2_row_1887 : indexedFinalGate seedPart2Row1887 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1887) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1887Mark00, checkedPart2Row1887Mark01, checkedPart2Row1887Mark02, checkedPart2Row1887Mark03, checkedPart2Row1887Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1887

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
