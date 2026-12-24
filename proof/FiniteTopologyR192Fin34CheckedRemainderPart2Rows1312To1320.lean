module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1312To1320
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1312Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1312 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1312 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1312Mark01]; decide +kernel

theorem checkedPart2Row1312Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1312 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1312 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1312Mark02]; decide +kernel

theorem checkedPart2Row1312Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1312 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1312 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1312Mark03]; decide +kernel

theorem checkedPart2Row1312Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1312 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1312 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1312Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1312 : indexedFinalGate seedPart2Row1312 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1312) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1312Mark01, checkedPart2Row1312Mark02, checkedPart2Row1312Mark03, checkedPart2Row1312Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1312

theorem checkedPart2Row1313Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1313 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1313 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1313Mark00]; decide +kernel

theorem checkedPart2Row1313Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1313 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1313 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1313Mark01]; decide +kernel

theorem checkedPart2Row1313Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1313 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1313 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1313Mark02]; decide +kernel

theorem checkedPart2Row1313Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1313 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1313 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1313Mark03]; decide +kernel

theorem checkedPart2Row1313Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1313 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1313 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1313Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1313 : indexedFinalGate seedPart2Row1313 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1313) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1313Mark00, checkedPart2Row1313Mark01, checkedPart2Row1313Mark02, checkedPart2Row1313Mark03, checkedPart2Row1313Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1313

theorem checkedPart2Row1314Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1314 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1314 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1314Mark00]; decide +kernel

theorem checkedPart2Row1314Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1314 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1314 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1314Mark01]; decide +kernel

theorem checkedPart2Row1314Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1314 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1314 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1314Mark02]; decide +kernel

theorem checkedPart2Row1314Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1314 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1314 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1314Mark03]; decide +kernel

theorem checkedPart2Row1314Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1314 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1314 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1314Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1314 : indexedFinalGate seedPart2Row1314 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1314) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1314Mark00, checkedPart2Row1314Mark01, checkedPart2Row1314Mark02, checkedPart2Row1314Mark03, checkedPart2Row1314Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1314

theorem checkedPart2Row1315Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1315 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1315 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1315Mark00]; decide +kernel

theorem checkedPart2Row1315Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1315 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1315 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1315Mark01]; decide +kernel

theorem checkedPart2Row1315Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1315 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1315 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1315Mark02]; decide +kernel

theorem checkedPart2Row1315Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1315 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1315 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1315Mark03]; decide +kernel

theorem checkedPart2Row1315Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1315 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1315 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1315Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1315 : indexedFinalGate seedPart2Row1315 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1315) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1315Mark00, checkedPart2Row1315Mark01, checkedPart2Row1315Mark02, checkedPart2Row1315Mark03, checkedPart2Row1315Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1315

theorem checkedPart2Row1316Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1316 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1316 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1316Mark00]; decide +kernel

theorem checkedPart2Row1316Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1316 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1316 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1316Mark01]; decide +kernel

theorem checkedPart2Row1316Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1316 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1316 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1316Mark02]; decide +kernel

theorem checkedPart2Row1316Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1316 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1316 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1316Mark03]; decide +kernel

theorem checkedPart2Row1316Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1316 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1316 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1316Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1316 : indexedFinalGate seedPart2Row1316 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1316) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1316Mark00, checkedPart2Row1316Mark01, checkedPart2Row1316Mark02, checkedPart2Row1316Mark03, checkedPart2Row1316Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1316

theorem checkedPart2Row1317Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1317 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1317 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1317Mark00]; decide +kernel

theorem checkedPart2Row1317Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1317 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1317 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1317Mark01]; decide +kernel

theorem checkedPart2Row1317Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1317 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1317 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1317Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1317 : indexedFinalGate seedPart2Row1317 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1317) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1317Mark00, checkedPart2Row1317Mark01, checkedPart2Row1317Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1317

theorem checkedPart2Row1318Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1318 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1318 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1318Mark00]; decide +kernel

theorem checkedPart2Row1318Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1318 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1318 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1318Mark01]; decide +kernel

theorem checkedPart2Row1318Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1318 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1318 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1318Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1318 : indexedFinalGate seedPart2Row1318 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1318) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1318Mark00, checkedPart2Row1318Mark01, checkedPart2Row1318Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1318

theorem checkedPart2Row1319Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1319 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1319 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1319Mark00]; decide +kernel

theorem checkedPart2Row1319Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1319 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1319 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1319Mark01]; decide +kernel

theorem checkedPart2Row1319Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1319 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1319 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1319Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_1319 : indexedFinalGate seedPart2Row1319 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1319) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1319Mark00, checkedPart2Row1319Mark01, checkedPart2Row1319Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1319

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
