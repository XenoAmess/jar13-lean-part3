module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1232To1240
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1232Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1232 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1232 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1232Mark00]; decide +kernel

theorem checkedPart2Row1232Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1232 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1232 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1232Mark01]; decide +kernel

theorem checkedPart2Row1232Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1232 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1232 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1232Mark02]; decide +kernel

theorem checkedPart2Row1232Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1232 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1232 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1232Mark03]; decide +kernel

theorem checkedPart2Row1232Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1232 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1232 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1232Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1232 : indexedFinalGate seedPart2Row1232 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1232) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1232Mark00, checkedPart2Row1232Mark01, checkedPart2Row1232Mark02, checkedPart2Row1232Mark03, checkedPart2Row1232Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1232

theorem checkedPart2Row1233Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1233 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1233 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1233Mark00]; decide +kernel

theorem checkedPart2Row1233Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1233 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1233 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1233Mark01]; decide +kernel

theorem checkedPart2Row1233Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1233 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1233 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1233Mark02]; decide +kernel

theorem checkedPart2Row1233Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1233 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1233 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1233Mark03]; decide +kernel

theorem checkedPart2Row1233Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1233 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1233 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1233Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1233 : indexedFinalGate seedPart2Row1233 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1233) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1233Mark00, checkedPart2Row1233Mark01, checkedPart2Row1233Mark02, checkedPart2Row1233Mark03, checkedPart2Row1233Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1233

theorem checkedPart2Row1234Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1234 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1234 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1234Mark00]; decide +kernel

theorem checkedPart2Row1234Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1234 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1234 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1234Mark01]; decide +kernel

theorem checkedPart2Row1234Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1234 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1234 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1234Mark02]; decide +kernel

theorem checkedPart2Row1234Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1234 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1234 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1234Mark03]; decide +kernel

theorem checkedPart2Row1234Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1234 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1234 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1234Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1234 : indexedFinalGate seedPart2Row1234 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1234) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1234Mark00, checkedPart2Row1234Mark01, checkedPart2Row1234Mark02, checkedPart2Row1234Mark03, checkedPart2Row1234Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1234

theorem checkedPart2Row1235Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1235 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1235 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1235Mark01]; decide +kernel

theorem checkedPart2Row1235Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1235 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1235 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1235Mark02]; decide +kernel

theorem checkedPart2Row1235Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1235 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1235 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1235Mark03]; decide +kernel

theorem checkedPart2Row1235Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1235 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1235 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1235Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1235 : indexedFinalGate seedPart2Row1235 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1235) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1235Mark01, checkedPart2Row1235Mark02, checkedPart2Row1235Mark03, checkedPart2Row1235Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1235

theorem checkedPart2Row1236Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1236 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1236 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1236Mark00]; decide +kernel

theorem checkedPart2Row1236Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1236 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1236 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1236Mark01]; decide +kernel

theorem checkedPart2Row1236Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1236 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1236 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1236Mark02]; decide +kernel

theorem checkedPart2Row1236Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1236 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1236 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1236Mark03]; decide +kernel

theorem checkedPart2Row1236Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1236 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1236 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1236Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1236 : indexedFinalGate seedPart2Row1236 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1236) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1236Mark00, checkedPart2Row1236Mark01, checkedPart2Row1236Mark02, checkedPart2Row1236Mark03, checkedPart2Row1236Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1236

theorem checkedPart2Row1237Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1237 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1237 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1237Mark00]; decide +kernel

theorem checkedPart2Row1237Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1237 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1237 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1237Mark01]; decide +kernel

theorem checkedPart2Row1237Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1237 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1237 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1237Mark02]; decide +kernel

theorem checkedPart2Row1237Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1237 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1237 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1237Mark03]; decide +kernel

theorem checkedPart2Row1237Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1237 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1237 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1237Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1237 : indexedFinalGate seedPart2Row1237 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1237) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1237Mark00, checkedPart2Row1237Mark01, checkedPart2Row1237Mark02, checkedPart2Row1237Mark03, checkedPart2Row1237Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1237

theorem checkedPart2Row1238Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1238 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1238 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1238Mark00]; decide +kernel

theorem checkedPart2Row1238Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1238 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1238 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1238Mark01]; decide +kernel

theorem checkedPart2Row1238Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1238 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1238 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1238Mark02]; decide +kernel

theorem checkedPart2Row1238Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1238 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1238 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1238Mark03]; decide +kernel

theorem checkedPart2Row1238Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1238 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1238 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1238Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1238 : indexedFinalGate seedPart2Row1238 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1238) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1238Mark00, checkedPart2Row1238Mark01, checkedPart2Row1238Mark02, checkedPart2Row1238Mark03, checkedPart2Row1238Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1238

theorem checkedPart2Row1239Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1239 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1239 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1239Mark00]; decide +kernel

theorem checkedPart2Row1239Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1239 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1239 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1239Mark01]; decide +kernel

theorem checkedPart2Row1239Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1239 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1239 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1239Mark02]; decide +kernel

theorem checkedPart2Row1239Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1239 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1239 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1239Mark03]; decide +kernel

theorem checkedPart2Row1239Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1239 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1239 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1239Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1239 : indexedFinalGate seedPart2Row1239 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1239) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1239Mark00, checkedPart2Row1239Mark01, checkedPart2Row1239Mark02, checkedPart2Row1239Mark03, checkedPart2Row1239Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1239

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
