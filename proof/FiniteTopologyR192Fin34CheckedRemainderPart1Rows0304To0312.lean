module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0304To0312
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0304Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0304 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0304 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0304Mark00]; decide +kernel

theorem checkedPart1Row0304Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0304 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0304 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0304Mark01]; decide +kernel

theorem checkedPart1Row0304Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0304 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0304 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0304Mark02]; decide +kernel

theorem checkedPart1Row0304Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0304 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0304 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0304Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0304 : indexedFinalGate seedPart1Row0304 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0304) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0304Mark00, checkedPart1Row0304Mark01, checkedPart1Row0304Mark02, checkedPart1Row0304Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0304

theorem checkedPart1Row0305Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0305 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0305 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0305Mark00]; decide +kernel

theorem checkedPart1Row0305Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0305 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0305 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0305Mark01]; decide +kernel

theorem checkedPart1Row0305Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0305 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0305 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0305Mark02]; decide +kernel

theorem checkedPart1Row0305Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0305 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0305 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0305Mark03]; decide +kernel

theorem checkedPart1Row0305Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0305 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0305 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0305Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0305 : indexedFinalGate seedPart1Row0305 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0305) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0305Mark00, checkedPart1Row0305Mark01, checkedPart1Row0305Mark02, checkedPart1Row0305Mark03, checkedPart1Row0305Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0305

theorem checkedPart1Row0306Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0306 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0306 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0306Mark00]; decide +kernel

theorem checkedPart1Row0306Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0306 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0306 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0306Mark01]; decide +kernel

theorem checkedPart1Row0306Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0306 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0306 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0306Mark02]; decide +kernel

theorem checkedPart1Row0306Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0306 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0306 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0306Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0306 : indexedFinalGate seedPart1Row0306 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0306) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0306Mark00, checkedPart1Row0306Mark01, checkedPart1Row0306Mark02, checkedPart1Row0306Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0306

theorem checkedPart1Row0307Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0307 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0307 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0307Mark00]; decide +kernel

theorem checkedPart1Row0307Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0307 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0307 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0307Mark01]; decide +kernel

theorem checkedPart1Row0307Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0307 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0307 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0307Mark02]; decide +kernel

theorem checkedPart1Row0307Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0307 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0307 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0307Mark03]; decide +kernel

theorem checkedPart1Row0307Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0307 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0307 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0307Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0307 : indexedFinalGate seedPart1Row0307 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0307) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0307Mark00, checkedPart1Row0307Mark01, checkedPart1Row0307Mark02, checkedPart1Row0307Mark03, checkedPart1Row0307Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0307

theorem checkedPart1Row0308Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0308 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0308 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0308Mark00]; decide +kernel

theorem checkedPart1Row0308Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0308 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0308 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0308Mark01]; decide +kernel

theorem checkedPart1Row0308Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0308 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0308 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0308Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0308 : indexedFinalGate seedPart1Row0308 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0308) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0308Mark00, checkedPart1Row0308Mark01, checkedPart1Row0308Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0308

theorem checkedPart1Row0309Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0309 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0309 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0309Mark00]; decide +kernel

theorem checkedPart1Row0309Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0309 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0309 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0309Mark01]; decide +kernel

theorem checkedPart1Row0309Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0309 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0309 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0309Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0309 : indexedFinalGate seedPart1Row0309 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0309) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0309Mark00, checkedPart1Row0309Mark01, checkedPart1Row0309Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0309

theorem checkedPart1Row0310Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0310 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0310 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0310Mark00]; decide +kernel

theorem checkedPart1Row0310Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0310 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0310 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0310Mark01]; decide +kernel

theorem checkedPart1Row0310Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0310 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0310 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0310Mark02]; decide +kernel

theorem checkedPart1Row0310Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0310 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0310 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0310Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0310 : indexedFinalGate seedPart1Row0310 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0310) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0310Mark00, checkedPart1Row0310Mark01, checkedPart1Row0310Mark02, checkedPart1Row0310Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0310

theorem checkedPart1Row0311Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0311 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0311 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0311Mark00]; decide +kernel

theorem checkedPart1Row0311Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0311 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0311 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0311Mark01]; decide +kernel

theorem checkedPart1Row0311Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0311 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0311 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0311Mark02]; decide +kernel

theorem checkedPart1Row0311Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0311 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0311 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0311Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0311 : indexedFinalGate seedPart1Row0311 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0311) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0311Mark00, checkedPart1Row0311Mark01, checkedPart1Row0311Mark02, checkedPart1Row0311Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0311

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
