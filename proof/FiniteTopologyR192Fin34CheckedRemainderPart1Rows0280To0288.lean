module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0280To0288
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0280Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0280 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0280 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0280Mark00]; decide +kernel

theorem checkedPart1Row0280Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0280 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0280 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0280Mark01]; decide +kernel

theorem checkedPart1Row0280Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0280 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0280 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0280Mark02]; decide +kernel

theorem checkedPart1Row0280Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0280 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0280 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0280Mark03]; decide +kernel

theorem checkedPart1Row0280Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0280 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0280 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0280Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0280 : indexedFinalGate seedPart1Row0280 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0280) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0280Mark00, checkedPart1Row0280Mark01, checkedPart1Row0280Mark02, checkedPart1Row0280Mark03, checkedPart1Row0280Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0280

theorem checkedPart1Row0281Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0281 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0281 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0281Mark00]; decide +kernel

theorem checkedPart1Row0281Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0281 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0281 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0281Mark01]; decide +kernel

theorem checkedPart1Row0281Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0281 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0281 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0281Mark02]; decide +kernel

theorem checkedPart1Row0281Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0281 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0281 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0281Mark03]; decide +kernel

theorem checkedPart1Row0281Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0281 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0281 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0281Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0281 : indexedFinalGate seedPart1Row0281 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0281) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0281Mark00, checkedPart1Row0281Mark01, checkedPart1Row0281Mark02, checkedPart1Row0281Mark03, checkedPart1Row0281Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0281

theorem checkedPart1Row0282Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0282 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0282 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0282Mark00]; decide +kernel

theorem checkedPart1Row0282Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0282 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0282 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0282Mark01]; decide +kernel

theorem checkedPart1Row0282Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0282 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0282 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0282Mark02]; decide +kernel

theorem checkedPart1Row0282Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0282 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0282 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0282Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0282 : indexedFinalGate seedPart1Row0282 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0282) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0282Mark00, checkedPart1Row0282Mark01, checkedPart1Row0282Mark02, checkedPart1Row0282Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0282

theorem checkedPart1Row0283Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0283 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0283 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0283Mark00]; decide +kernel

theorem checkedPart1Row0283Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0283 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0283 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0283Mark01]; decide +kernel

theorem checkedPart1Row0283Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0283 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0283 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0283Mark02]; decide +kernel

theorem checkedPart1Row0283Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0283 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0283 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0283Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0283 : indexedFinalGate seedPart1Row0283 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0283) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0283Mark00, checkedPart1Row0283Mark01, checkedPart1Row0283Mark02, checkedPart1Row0283Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0283

theorem checkedPart1Row0284Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0284 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0284 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0284Mark00]; decide +kernel

theorem checkedPart1Row0284Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0284 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0284 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0284Mark01]; decide +kernel

theorem checkedPart1Row0284Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0284 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0284 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0284Mark02]; decide +kernel

theorem checkedPart1Row0284Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0284 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0284 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0284Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0284 : indexedFinalGate seedPart1Row0284 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0284) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0284Mark00, checkedPart1Row0284Mark01, checkedPart1Row0284Mark02, checkedPart1Row0284Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0284

theorem checkedPart1Row0285Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0285 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0285 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0285Mark00]; decide +kernel

theorem checkedPart1Row0285Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0285 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0285 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0285Mark01]; decide +kernel

theorem checkedPart1Row0285Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0285 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0285 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0285Mark02]; decide +kernel

theorem checkedPart1Row0285Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0285 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0285 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0285Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0285 : indexedFinalGate seedPart1Row0285 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0285) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0285Mark00, checkedPart1Row0285Mark01, checkedPart1Row0285Mark02, checkedPart1Row0285Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0285

theorem checkedPart1Row0286Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0286 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0286 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0286Mark00]; decide +kernel

theorem checkedPart1Row0286Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0286 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0286 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0286Mark01]; decide +kernel

theorem checkedPart1Row0286Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0286 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0286 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0286Mark02]; decide +kernel

theorem checkedPart1Row0286Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0286 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0286 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0286Mark03]; decide +kernel

theorem checkedPart1Row0286Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0286 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0286 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0286Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0286 : indexedFinalGate seedPart1Row0286 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0286) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0286Mark00, checkedPart1Row0286Mark01, checkedPart1Row0286Mark02, checkedPart1Row0286Mark03, checkedPart1Row0286Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0286

theorem checkedPart1Row0287Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0287 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0287 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0287Mark00]; decide +kernel

theorem checkedPart1Row0287Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0287 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0287 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0287Mark01]; decide +kernel

theorem checkedPart1Row0287Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0287 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0287 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0287Mark02]; decide +kernel

theorem checkedPart1Row0287Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0287 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0287 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0287Mark03]; decide +kernel

theorem checkedPart1Row0287Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0287 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0287 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0287Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0287 : indexedFinalGate seedPart1Row0287 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0287) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0287Mark00, checkedPart1Row0287Mark01, checkedPart1Row0287Mark02, checkedPart1Row0287Mark03, checkedPart1Row0287Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0287

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
