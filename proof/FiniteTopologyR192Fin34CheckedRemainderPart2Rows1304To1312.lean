module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1304To1312
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1304Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1304 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1304 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1304Mark00]; decide +kernel

theorem checkedPart2Row1304Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1304 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1304 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1304Mark01]; decide +kernel

theorem checkedPart2Row1304Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1304 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1304 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1304Mark02]; decide +kernel

theorem checkedPart2Row1304Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1304 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1304 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1304Mark03]; decide +kernel

theorem checkedPart2Row1304Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1304 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1304 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1304Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1304 : indexedFinalGate seedPart2Row1304 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1304) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1304Mark00, checkedPart2Row1304Mark01, checkedPart2Row1304Mark02, checkedPart2Row1304Mark03, checkedPart2Row1304Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1304

theorem checkedPart2Row1305Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1305 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1305 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1305Mark00]; decide +kernel

theorem checkedPart2Row1305Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1305 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1305 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1305Mark01]; decide +kernel

theorem checkedPart2Row1305Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1305 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1305 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1305Mark02]; decide +kernel

theorem checkedPart2Row1305Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1305 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1305 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1305Mark03]; decide +kernel

theorem checkedPart2Row1305Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1305 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1305 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1305Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1305 : indexedFinalGate seedPart2Row1305 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1305) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1305Mark00, checkedPart2Row1305Mark01, checkedPart2Row1305Mark02, checkedPart2Row1305Mark03, checkedPart2Row1305Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1305

theorem checkedPart2Row1306Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1306 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1306 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1306Mark00]; decide +kernel

theorem checkedPart2Row1306Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1306 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1306 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1306Mark01]; decide +kernel

theorem checkedPart2Row1306Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1306 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1306 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1306Mark02]; decide +kernel

theorem checkedPart2Row1306Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1306 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1306 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1306Mark03]; decide +kernel

theorem checkedPart2Row1306Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1306 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1306 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1306Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1306 : indexedFinalGate seedPart2Row1306 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1306) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1306Mark00, checkedPart2Row1306Mark01, checkedPart2Row1306Mark02, checkedPart2Row1306Mark03, checkedPart2Row1306Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1306

theorem checkedPart2Row1307Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1307 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1307 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1307Mark01]; decide +kernel

theorem checkedPart2Row1307Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1307 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1307 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1307Mark02]; decide +kernel

theorem checkedPart2Row1307Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1307 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1307 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1307Mark03]; decide +kernel

theorem checkedPart2Row1307Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1307 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1307 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1307Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1307 : indexedFinalGate seedPart2Row1307 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1307) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1307Mark01, checkedPart2Row1307Mark02, checkedPart2Row1307Mark03, checkedPart2Row1307Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1307

theorem checkedPart2Row1308Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1308 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1308 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1308Mark00]; decide +kernel

theorem checkedPart2Row1308Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1308 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1308 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1308Mark01]; decide +kernel

theorem checkedPart2Row1308Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1308 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1308 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1308Mark02]; decide +kernel

theorem checkedPart2Row1308Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1308 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1308 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1308Mark03]; decide +kernel

theorem checkedPart2Row1308Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1308 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1308 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1308Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1308 : indexedFinalGate seedPart2Row1308 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1308) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1308Mark00, checkedPart2Row1308Mark01, checkedPart2Row1308Mark02, checkedPart2Row1308Mark03, checkedPart2Row1308Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1308

theorem checkedPart2Row1309Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1309 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1309 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1309Mark00]; decide +kernel

theorem checkedPart2Row1309Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1309 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1309 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1309Mark01]; decide +kernel

theorem checkedPart2Row1309Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1309 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1309 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1309Mark02]; decide +kernel

theorem checkedPart2Row1309Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1309 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1309 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1309Mark03]; decide +kernel

theorem checkedPart2Row1309Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1309 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1309 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1309Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1309 : indexedFinalGate seedPart2Row1309 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1309) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1309Mark00, checkedPart2Row1309Mark01, checkedPart2Row1309Mark02, checkedPart2Row1309Mark03, checkedPart2Row1309Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1309

theorem checkedPart2Row1310Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1310 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1310 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1310Mark00]; decide +kernel

theorem checkedPart2Row1310Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1310 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1310 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1310Mark01]; decide +kernel

theorem checkedPart2Row1310Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1310 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1310 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1310Mark02]; decide +kernel

theorem checkedPart2Row1310Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1310 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1310 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1310Mark03]; decide +kernel

theorem checkedPart2Row1310Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1310 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1310 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1310Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1310 : indexedFinalGate seedPart2Row1310 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1310) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1310Mark00, checkedPart2Row1310Mark01, checkedPart2Row1310Mark02, checkedPart2Row1310Mark03, checkedPart2Row1310Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1310

theorem checkedPart2Row1311Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1311 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1311 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1311Mark00]; decide +kernel

theorem checkedPart2Row1311Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1311 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1311 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1311Mark01]; decide +kernel

theorem checkedPart2Row1311Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1311 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1311 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1311Mark02]; decide +kernel

theorem checkedPart2Row1311Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1311 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1311 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1311Mark03]; decide +kernel

theorem checkedPart2Row1311Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1311 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1311 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1311Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1311 : indexedFinalGate seedPart2Row1311 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1311) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1311Mark00, checkedPart2Row1311Mark01, checkedPart2Row1311Mark02, checkedPart2Row1311Mark03, checkedPart2Row1311Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1311

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
