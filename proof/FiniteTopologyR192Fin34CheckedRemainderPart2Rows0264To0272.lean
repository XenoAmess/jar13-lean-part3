module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0264To0272
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0264Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0264 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0264 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0264Mark00]; decide +kernel

theorem checkedPart2Row0264Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0264 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0264 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0264Mark01]; decide +kernel

theorem checkedPart2Row0264Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0264 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0264 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0264Mark02]; decide +kernel

theorem checkedPart2Row0264Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0264 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0264 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0264Mark03]; decide +kernel

theorem checkedPart2Row0264Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0264 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0264 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0264Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0264 : indexedFinalGate seedPart2Row0264 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0264) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0264Mark00, checkedPart2Row0264Mark01, checkedPart2Row0264Mark02, checkedPart2Row0264Mark03, checkedPart2Row0264Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0264

theorem checkedPart2Row0265Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0265 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0265 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0265Mark00]; decide +kernel

theorem checkedPart2Row0265Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0265 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0265 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0265Mark01]; decide +kernel

theorem checkedPart2Row0265Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0265 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0265 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0265Mark02]; decide +kernel

theorem checkedPart2Row0265Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0265 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0265 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0265Mark03]; decide +kernel

theorem checkedPart2Row0265Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0265 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0265 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0265Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0265 : indexedFinalGate seedPart2Row0265 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0265) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0265Mark00, checkedPart2Row0265Mark01, checkedPart2Row0265Mark02, checkedPart2Row0265Mark03, checkedPart2Row0265Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0265

theorem checkedPart2Row0266Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0266 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0266 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0266Mark00]; decide +kernel

theorem checkedPart2Row0266Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0266 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0266 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0266Mark01]; decide +kernel

theorem checkedPart2Row0266Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0266 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0266 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0266Mark02]; decide +kernel

theorem checkedPart2Row0266Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0266 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0266 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0266Mark03]; decide +kernel

theorem checkedPart2Row0266Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0266 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0266 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0266Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0266 : indexedFinalGate seedPart2Row0266 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0266) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0266Mark00, checkedPart2Row0266Mark01, checkedPart2Row0266Mark02, checkedPart2Row0266Mark03, checkedPart2Row0266Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0266

theorem checkedPart2Row0267Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0267 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0267 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0267Mark00]; decide +kernel

theorem checkedPart2Row0267Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0267 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0267 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0267Mark01]; decide +kernel

theorem checkedPart2Row0267Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0267 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0267 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0267Mark02]; decide +kernel

theorem checkedPart2Row0267Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0267 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0267 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0267Mark03]; decide +kernel

theorem checkedPart2Row0267Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0267 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0267 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0267Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0267 : indexedFinalGate seedPart2Row0267 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0267) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0267Mark00, checkedPart2Row0267Mark01, checkedPart2Row0267Mark02, checkedPart2Row0267Mark03, checkedPart2Row0267Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0267

theorem checkedPart2Row0268Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0268 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0268 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0268Mark00]; decide +kernel

theorem checkedPart2Row0268Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0268 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0268 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0268Mark01]; decide +kernel

theorem checkedPart2Row0268Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0268 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0268 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0268Mark02]; decide +kernel

theorem checkedPart2Row0268Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0268 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0268 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0268Mark03]; decide +kernel

theorem checkedPart2Row0268Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0268 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0268 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0268Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0268 : indexedFinalGate seedPart2Row0268 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0268) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0268Mark00, checkedPart2Row0268Mark01, checkedPart2Row0268Mark02, checkedPart2Row0268Mark03, checkedPart2Row0268Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0268

theorem checkedPart2Row0269Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0269 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0269 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0269Mark00]; decide +kernel

theorem checkedPart2Row0269Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0269 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0269 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0269Mark01]; decide +kernel

theorem checkedPart2Row0269Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0269 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0269 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0269Mark02]; decide +kernel

theorem checkedPart2Row0269Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0269 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0269 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0269Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0269 : indexedFinalGate seedPart2Row0269 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0269) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0269Mark00, checkedPart2Row0269Mark01, checkedPart2Row0269Mark02, checkedPart2Row0269Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0269

theorem checkedPart2Row0270Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0270 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0270 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0270Mark00]; decide +kernel

theorem checkedPart2Row0270Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0270 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0270 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0270Mark01]; decide +kernel

theorem checkedPart2Row0270Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0270 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0270 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0270Mark02]; decide +kernel

theorem checkedPart2Row0270Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0270 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0270 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0270Mark03]; decide +kernel

theorem checkedPart2Row0270Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0270 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0270 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0270Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0270 : indexedFinalGate seedPart2Row0270 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0270) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0270Mark00, checkedPart2Row0270Mark01, checkedPart2Row0270Mark02, checkedPart2Row0270Mark03, checkedPart2Row0270Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0270

theorem checkedPart2Row0271Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0271 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0271 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0271Mark00]; decide +kernel

theorem checkedPart2Row0271Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0271 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0271 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0271Mark01]; decide +kernel

theorem checkedPart2Row0271Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0271 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0271 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0271Mark02]; decide +kernel

theorem checkedPart2Row0271Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0271 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0271 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0271Mark03]; decide +kernel

theorem checkedPart2Row0271Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0271 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0271 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0271Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0271 : indexedFinalGate seedPart2Row0271 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0271) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0271Mark00, checkedPart2Row0271Mark01, checkedPart2Row0271Mark02, checkedPart2Row0271Mark03, checkedPart2Row0271Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0271

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
