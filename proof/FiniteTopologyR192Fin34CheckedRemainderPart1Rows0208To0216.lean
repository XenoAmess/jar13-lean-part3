module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0208To0216
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0208Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0208 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0208 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0208Mark00]; decide +kernel

theorem checkedPart1Row0208Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0208 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0208 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0208Mark01]; decide +kernel

theorem checkedPart1Row0208Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0208 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0208 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0208Mark02]; decide +kernel

theorem checkedPart1Row0208Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0208 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0208 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0208Mark03]; decide +kernel

theorem checkedPart1Row0208Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0208 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0208 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0208Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0208 : indexedFinalGate seedPart1Row0208 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0208) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0208Mark00, checkedPart1Row0208Mark01, checkedPart1Row0208Mark02, checkedPart1Row0208Mark03, checkedPart1Row0208Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0208

theorem checkedPart1Row0209Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0209 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0209 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0209Mark00]; decide +kernel

theorem checkedPart1Row0209Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0209 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0209 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0209Mark01]; decide +kernel

theorem checkedPart1Row0209Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0209 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0209 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0209Mark02]; decide +kernel

theorem checkedPart1Row0209Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0209 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0209 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0209Mark03]; decide +kernel

theorem checkedPart1Row0209Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0209 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0209 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0209Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0209 : indexedFinalGate seedPart1Row0209 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0209) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0209Mark00, checkedPart1Row0209Mark01, checkedPart1Row0209Mark02, checkedPart1Row0209Mark03, checkedPart1Row0209Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0209

theorem checkedPart1Row0210Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0210 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0210 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0210Mark00]; decide +kernel

theorem checkedPart1Row0210Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0210 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0210 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0210Mark01]; decide +kernel

theorem checkedPart1Row0210Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0210 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0210 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0210Mark02]; decide +kernel

theorem checkedPart1Row0210Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0210 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0210 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0210Mark03]; decide +kernel

theorem checkedPart1Row0210Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0210 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0210 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0210Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0210 : indexedFinalGate seedPart1Row0210 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0210) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0210Mark00, checkedPart1Row0210Mark01, checkedPart1Row0210Mark02, checkedPart1Row0210Mark03, checkedPart1Row0210Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0210

theorem checkedPart1Row0211Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0211 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0211 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0211Mark00]; decide +kernel

theorem checkedPart1Row0211Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0211 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0211 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0211Mark01]; decide +kernel

theorem checkedPart1Row0211Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0211 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0211 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0211Mark02]; decide +kernel

theorem checkedPart1Row0211Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0211 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0211 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0211Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0211 : indexedFinalGate seedPart1Row0211 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0211) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0211Mark00, checkedPart1Row0211Mark01, checkedPart1Row0211Mark02, checkedPart1Row0211Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0211

theorem checkedPart1Row0212Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0212 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0212 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0212Mark00]; decide +kernel

theorem checkedPart1Row0212Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0212 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0212 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0212Mark01]; decide +kernel

theorem checkedPart1Row0212Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0212 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0212 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0212Mark02]; decide +kernel

theorem checkedPart1Row0212Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0212 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0212 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0212Mark03]; decide +kernel

theorem checkedPart1Row0212Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0212 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0212 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0212Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0212 : indexedFinalGate seedPart1Row0212 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0212) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0212Mark00, checkedPart1Row0212Mark01, checkedPart1Row0212Mark02, checkedPart1Row0212Mark03, checkedPart1Row0212Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0212

theorem checkedPart1Row0213Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0213 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0213 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0213Mark00]; decide +kernel

theorem checkedPart1Row0213Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0213 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0213 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0213Mark01]; decide +kernel

theorem checkedPart1Row0213Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0213 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0213 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0213Mark02]; decide +kernel

theorem checkedPart1Row0213Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0213 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0213 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0213Mark03]; decide +kernel

theorem checkedPart1Row0213Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0213 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0213 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0213Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0213 : indexedFinalGate seedPart1Row0213 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0213) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0213Mark00, checkedPart1Row0213Mark01, checkedPart1Row0213Mark02, checkedPart1Row0213Mark03, checkedPart1Row0213Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0213

theorem checkedPart1Row0214Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0214 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0214 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0214Mark00]; decide +kernel

theorem checkedPart1Row0214Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0214 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0214 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0214Mark01]; decide +kernel

theorem checkedPart1Row0214Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0214 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0214 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0214Mark02]; decide +kernel

theorem checkedPart1Row0214Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0214 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0214 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0214Mark03]; decide +kernel

theorem checkedPart1Row0214Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0214 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0214 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0214Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0214 : indexedFinalGate seedPart1Row0214 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0214) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0214Mark00, checkedPart1Row0214Mark01, checkedPart1Row0214Mark02, checkedPart1Row0214Mark03, checkedPart1Row0214Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0214

theorem checkedPart1Row0215Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0215 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0215 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0215Mark00]; decide +kernel

theorem checkedPart1Row0215Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0215 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0215 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0215Mark01]; decide +kernel

theorem checkedPart1Row0215Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0215 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0215 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0215Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0215 : indexedFinalGate seedPart1Row0215 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0215) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0215Mark00, checkedPart1Row0215Mark01, checkedPart1Row0215Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0215

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
