module

public import FiniteTopologyR192Fin34PureRemainder4808Rows032To036
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row032Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row032 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row032 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row032Mark00]; decide +kernel

theorem checked4808Row032Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row032 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row032 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row032Mark01]; decide +kernel

theorem checked4808Row032Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row032 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row032 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row032Mark02]; decide +kernel

theorem checked4808Row032Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row032 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row032 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row032Mark03]; decide +kernel

theorem checked4808Row032Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row032 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row032 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row032Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_032 : indexedFinalGate seed4808Row032 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row032) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row032Mark00, checked4808Row032Mark01, checked4808Row032Mark02, checked4808Row032Mark03, checked4808Row032Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_032

theorem checked4808Row033Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row033 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row033 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row033Mark00]; decide +kernel

theorem checked4808Row033Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row033 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row033 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row033Mark01]; decide +kernel

theorem checked4808Row033Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row033 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row033 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row033Mark02]; decide +kernel

theorem checked4808Row033Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row033 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row033 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row033Mark03]; decide +kernel

theorem checked4808Row033Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row033 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row033 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row033Mark04]; decide +kernel

theorem indexed_final_gate_4808_row_033 : indexedFinalGate seed4808Row033 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row033) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row033Mark00, checked4808Row033Mark01, checked4808Row033Mark02, checked4808Row033Mark03, checked4808Row033Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_033

theorem checked4808Row034Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row034 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row034 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row034Mark00]; decide +kernel

theorem checked4808Row034Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row034 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row034 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row034Mark01]; decide +kernel

theorem checked4808Row034Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row034 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row034 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row034Mark02]; decide +kernel

theorem checked4808Row034Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row034 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row034 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row034Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_034 : indexedFinalGate seed4808Row034 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row034) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row034Mark00, checked4808Row034Mark01, checked4808Row034Mark02, checked4808Row034Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_034

theorem checked4808Row035Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row035 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row035 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row035Mark00]; decide +kernel

theorem checked4808Row035Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row035 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row035 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row035Mark01]; decide +kernel

theorem checked4808Row035Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row035 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row035 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row035Mark02]; decide +kernel

theorem checked4808Row035Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row035 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row035 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row035Mark03]; decide +kernel

theorem indexed_final_gate_4808_row_035 : indexedFinalGate seed4808Row035 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row035) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row035Mark00, checked4808Row035Mark01, checked4808Row035Mark02, checked4808Row035Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_035

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
