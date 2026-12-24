module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1264To1272
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1264Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1264 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1264 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1264Mark00]; decide +kernel

theorem checkedPart2Row1264Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1264 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1264 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1264Mark01]; decide +kernel

theorem checkedPart2Row1264Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1264 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1264 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1264Mark02]; decide +kernel

theorem checkedPart2Row1264Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1264 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1264 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1264Mark03]; decide +kernel

theorem checkedPart2Row1264Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1264 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1264 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1264Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1264 : indexedFinalGate seedPart2Row1264 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1264) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1264Mark00, checkedPart2Row1264Mark01, checkedPart2Row1264Mark02, checkedPart2Row1264Mark03, checkedPart2Row1264Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1264

theorem checkedPart2Row1265Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1265 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1265 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1265Mark00]; decide +kernel

theorem checkedPart2Row1265Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1265 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1265 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1265Mark01]; decide +kernel

theorem checkedPart2Row1265Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1265 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1265 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1265Mark02]; decide +kernel

theorem checkedPart2Row1265Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1265 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1265 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1265Mark03]; decide +kernel

theorem checkedPart2Row1265Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1265 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1265 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1265Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1265 : indexedFinalGate seedPart2Row1265 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1265) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1265Mark00, checkedPart2Row1265Mark01, checkedPart2Row1265Mark02, checkedPart2Row1265Mark03, checkedPart2Row1265Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1265

theorem checkedPart2Row1266Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1266 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1266 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1266Mark00]; decide +kernel

theorem checkedPart2Row1266Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1266 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1266 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1266Mark01]; decide +kernel

theorem checkedPart2Row1266Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1266 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1266 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1266Mark02]; decide +kernel

theorem checkedPart2Row1266Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1266 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1266 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1266Mark03]; decide +kernel

theorem checkedPart2Row1266Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1266 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1266 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1266Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1266 : indexedFinalGate seedPart2Row1266 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1266) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1266Mark00, checkedPart2Row1266Mark01, checkedPart2Row1266Mark02, checkedPart2Row1266Mark03, checkedPart2Row1266Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1266

theorem checkedPart2Row1267Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1267 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1267 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1267Mark00]; decide +kernel

theorem checkedPart2Row1267Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1267 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1267 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1267Mark01]; decide +kernel

theorem checkedPart2Row1267Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1267 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1267 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1267Mark02]; decide +kernel

theorem checkedPart2Row1267Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1267 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1267 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1267Mark03]; decide +kernel

theorem checkedPart2Row1267Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1267 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1267 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1267Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1267 : indexedFinalGate seedPart2Row1267 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1267) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1267Mark00, checkedPart2Row1267Mark01, checkedPart2Row1267Mark02, checkedPart2Row1267Mark03, checkedPart2Row1267Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1267

theorem checkedPart2Row1268Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1268 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1268 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1268Mark00]; decide +kernel

theorem checkedPart2Row1268Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1268 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1268 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1268Mark01]; decide +kernel

theorem checkedPart2Row1268Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1268 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1268 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1268Mark02]; decide +kernel

theorem checkedPart2Row1268Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1268 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1268 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1268Mark03]; decide +kernel

theorem checkedPart2Row1268Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1268 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1268 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1268Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1268 : indexedFinalGate seedPart2Row1268 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1268) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1268Mark00, checkedPart2Row1268Mark01, checkedPart2Row1268Mark02, checkedPart2Row1268Mark03, checkedPart2Row1268Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1268

theorem checkedPart2Row1269Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1269 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1269 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1269Mark00]; decide +kernel

theorem checkedPart2Row1269Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1269 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1269 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1269Mark01]; decide +kernel

theorem checkedPart2Row1269Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1269 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1269 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1269Mark02]; decide +kernel

theorem checkedPart2Row1269Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1269 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1269 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1269Mark03]; decide +kernel

theorem checkedPart2Row1269Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1269 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1269 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1269Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1269 : indexedFinalGate seedPart2Row1269 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1269) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1269Mark00, checkedPart2Row1269Mark01, checkedPart2Row1269Mark02, checkedPart2Row1269Mark03, checkedPart2Row1269Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1269

theorem checkedPart2Row1270Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1270 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1270 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1270Mark00]; decide +kernel

theorem checkedPart2Row1270Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1270 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1270 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1270Mark01]; decide +kernel

theorem checkedPart2Row1270Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1270 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1270 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1270Mark02]; decide +kernel

theorem checkedPart2Row1270Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1270 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1270 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1270Mark03]; decide +kernel

theorem checkedPart2Row1270Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1270 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1270 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1270Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1270 : indexedFinalGate seedPart2Row1270 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1270) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1270Mark00, checkedPart2Row1270Mark01, checkedPart2Row1270Mark02, checkedPart2Row1270Mark03, checkedPart2Row1270Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1270

theorem checkedPart2Row1271Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1271 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1271 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1271Mark01]; decide +kernel

theorem checkedPart2Row1271Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1271 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1271 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1271Mark02]; decide +kernel

theorem checkedPart2Row1271Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1271 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1271 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1271Mark03]; decide +kernel

theorem checkedPart2Row1271Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1271 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1271 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1271Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1271 : indexedFinalGate seedPart2Row1271 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1271) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1271Mark01, checkedPart2Row1271Mark02, checkedPart2Row1271Mark03, checkedPart2Row1271Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1271

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
