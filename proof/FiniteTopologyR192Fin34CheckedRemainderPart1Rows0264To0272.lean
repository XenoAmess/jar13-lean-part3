module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0264To0272
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0264Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0264 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0264 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0264Mark00]; decide +kernel

theorem checkedPart1Row0264Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0264 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0264 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0264Mark01]; decide +kernel

theorem checkedPart1Row0264Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0264 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0264 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0264Mark02]; decide +kernel

theorem checkedPart1Row0264Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0264 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0264 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0264Mark03]; decide +kernel

theorem checkedPart1Row0264Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0264 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0264 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0264Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0264 : indexedFinalGate seedPart1Row0264 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0264) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0264Mark00, checkedPart1Row0264Mark01, checkedPart1Row0264Mark02, checkedPart1Row0264Mark03, checkedPart1Row0264Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0264

theorem checkedPart1Row0265Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0265 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0265 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0265Mark00]; decide +kernel

theorem checkedPart1Row0265Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0265 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0265 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0265Mark01]; decide +kernel

theorem checkedPart1Row0265Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0265 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0265 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0265Mark02]; decide +kernel

theorem checkedPart1Row0265Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0265 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0265 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0265Mark03]; decide +kernel

theorem checkedPart1Row0265Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0265 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0265 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0265Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0265 : indexedFinalGate seedPart1Row0265 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0265) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0265Mark00, checkedPart1Row0265Mark01, checkedPart1Row0265Mark02, checkedPart1Row0265Mark03, checkedPart1Row0265Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0265

theorem checkedPart1Row0266Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0266 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0266 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0266Mark00]; decide +kernel

theorem checkedPart1Row0266Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0266 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0266 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0266Mark01]; decide +kernel

theorem checkedPart1Row0266Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0266 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0266 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0266Mark02]; decide +kernel

theorem checkedPart1Row0266Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0266 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0266 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0266Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0266 : indexedFinalGate seedPart1Row0266 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0266) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0266Mark00, checkedPart1Row0266Mark01, checkedPart1Row0266Mark02, checkedPart1Row0266Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0266

theorem checkedPart1Row0267Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0267 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0267 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0267Mark00]; decide +kernel

theorem checkedPart1Row0267Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0267 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0267 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0267Mark01]; decide +kernel

theorem checkedPart1Row0267Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0267 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0267 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0267Mark02]; decide +kernel

theorem checkedPart1Row0267Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0267 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0267 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0267Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0267 : indexedFinalGate seedPart1Row0267 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0267) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0267Mark00, checkedPart1Row0267Mark01, checkedPart1Row0267Mark02, checkedPart1Row0267Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0267

theorem checkedPart1Row0268Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0268 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0268 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0268Mark00]; decide +kernel

theorem checkedPart1Row0268Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0268 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0268 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0268Mark01]; decide +kernel

theorem checkedPart1Row0268Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0268 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0268 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0268Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0268 : indexedFinalGate seedPart1Row0268 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0268) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0268Mark00, checkedPart1Row0268Mark01, checkedPart1Row0268Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0268

theorem checkedPart1Row0269Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0269 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0269 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0269Mark00]; decide +kernel

theorem checkedPart1Row0269Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0269 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0269 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0269Mark01]; decide +kernel

theorem checkedPart1Row0269Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0269 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0269 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0269Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0269 : indexedFinalGate seedPart1Row0269 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0269) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0269Mark00, checkedPart1Row0269Mark01, checkedPart1Row0269Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0269

theorem checkedPart1Row0270Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0270 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0270 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0270Mark00]; decide +kernel

theorem checkedPart1Row0270Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0270 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0270 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0270Mark01]; decide +kernel

theorem checkedPart1Row0270Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0270 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0270 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0270Mark02]; decide +kernel

theorem checkedPart1Row0270Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0270 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0270 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0270Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0270 : indexedFinalGate seedPart1Row0270 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0270) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0270Mark00, checkedPart1Row0270Mark01, checkedPart1Row0270Mark02, checkedPart1Row0270Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0270

theorem checkedPart1Row0271Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0271 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0271 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0271Mark00]; decide +kernel

theorem checkedPart1Row0271Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0271 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0271 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0271Mark01]; decide +kernel

theorem checkedPart1Row0271Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0271 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0271 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0271Mark02]; decide +kernel

theorem checkedPart1Row0271Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0271 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0271 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0271Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0271 : indexedFinalGate seedPart1Row0271 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0271) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0271Mark00, checkedPart1Row0271Mark01, checkedPart1Row0271Mark02, checkedPart1Row0271Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0271

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
