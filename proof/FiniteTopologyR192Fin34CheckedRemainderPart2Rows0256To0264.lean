module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0256To0264
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0256Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0256 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0256 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0256Mark00]; decide +kernel

theorem checkedPart2Row0256Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0256 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0256 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0256Mark01]; decide +kernel

theorem checkedPart2Row0256Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0256 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0256 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0256Mark02]; decide +kernel

theorem checkedPart2Row0256Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0256 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0256 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0256Mark03]; decide +kernel

theorem checkedPart2Row0256Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0256 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0256 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0256Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0256 : indexedFinalGate seedPart2Row0256 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0256) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0256Mark00, checkedPart2Row0256Mark01, checkedPart2Row0256Mark02, checkedPart2Row0256Mark03, checkedPart2Row0256Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0256

theorem checkedPart2Row0257Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0257 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0257 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0257Mark00]; decide +kernel

theorem checkedPart2Row0257Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0257 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0257 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0257Mark01]; decide +kernel

theorem checkedPart2Row0257Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0257 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0257 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0257Mark02]; decide +kernel

theorem checkedPart2Row0257Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0257 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0257 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0257Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0257 : indexedFinalGate seedPart2Row0257 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0257) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0257Mark00, checkedPart2Row0257Mark01, checkedPart2Row0257Mark02, checkedPart2Row0257Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0257

theorem checkedPart2Row0258Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0258 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0258 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0258Mark00]; decide +kernel

theorem checkedPart2Row0258Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0258 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0258 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0258Mark01]; decide +kernel

theorem checkedPart2Row0258Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0258 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0258 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0258Mark02]; decide +kernel

theorem checkedPart2Row0258Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0258 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0258 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0258Mark03]; decide +kernel

theorem checkedPart2Row0258Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0258 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0258 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0258Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0258 : indexedFinalGate seedPart2Row0258 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0258) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0258Mark00, checkedPart2Row0258Mark01, checkedPart2Row0258Mark02, checkedPart2Row0258Mark03, checkedPart2Row0258Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0258

theorem checkedPart2Row0259Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0259 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0259 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0259Mark00]; decide +kernel

theorem checkedPart2Row0259Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0259 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0259 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0259Mark01]; decide +kernel

theorem checkedPart2Row0259Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0259 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0259 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0259Mark02]; decide +kernel

theorem checkedPart2Row0259Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0259 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0259 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0259Mark03]; decide +kernel

theorem checkedPart2Row0259Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0259 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0259 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0259Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0259 : indexedFinalGate seedPart2Row0259 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0259) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0259Mark00, checkedPart2Row0259Mark01, checkedPart2Row0259Mark02, checkedPart2Row0259Mark03, checkedPart2Row0259Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0259

theorem checkedPart2Row0260Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0260 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0260 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0260Mark00]; decide +kernel

theorem checkedPart2Row0260Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0260 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0260 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0260Mark01]; decide +kernel

theorem checkedPart2Row0260Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0260 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0260 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0260Mark02]; decide +kernel

theorem checkedPart2Row0260Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0260 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0260 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0260Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0260 : indexedFinalGate seedPart2Row0260 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0260) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0260Mark00, checkedPart2Row0260Mark01, checkedPart2Row0260Mark02, checkedPart2Row0260Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0260

theorem checkedPart2Row0261Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0261 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0261 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0261Mark00]; decide +kernel

theorem checkedPart2Row0261Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0261 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0261 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0261Mark01]; decide +kernel

theorem checkedPart2Row0261Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0261 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0261 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0261Mark02]; decide +kernel

theorem checkedPart2Row0261Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0261 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0261 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0261Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0261 : indexedFinalGate seedPart2Row0261 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0261) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0261Mark00, checkedPart2Row0261Mark01, checkedPart2Row0261Mark02, checkedPart2Row0261Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0261

theorem checkedPart2Row0262Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0262 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0262 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0262Mark00]; decide +kernel

theorem checkedPart2Row0262Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0262 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0262 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0262Mark01]; decide +kernel

theorem checkedPart2Row0262Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0262 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0262 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0262Mark02]; decide +kernel

theorem checkedPart2Row0262Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0262 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0262 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0262Mark03]; decide +kernel

theorem checkedPart2Row0262Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0262 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0262 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0262Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0262 : indexedFinalGate seedPart2Row0262 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0262) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0262Mark00, checkedPart2Row0262Mark01, checkedPart2Row0262Mark02, checkedPart2Row0262Mark03, checkedPart2Row0262Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0262

theorem checkedPart2Row0263Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0263 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0263 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0263Mark00]; decide +kernel

theorem checkedPart2Row0263Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0263 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0263 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0263Mark01]; decide +kernel

theorem checkedPart2Row0263Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0263 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0263 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0263Mark02]; decide +kernel

theorem checkedPart2Row0263Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0263 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0263 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0263Mark03]; decide +kernel

theorem checkedPart2Row0263Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0263 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0263 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0263Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0263 : indexedFinalGate seedPart2Row0263 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0263) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0263Mark00, checkedPart2Row0263Mark01, checkedPart2Row0263Mark02, checkedPart2Row0263Mark03, checkedPart2Row0263Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0263

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
