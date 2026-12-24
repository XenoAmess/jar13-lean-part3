module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1256To1264
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1256Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1256 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1256 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1256Mark00]; decide +kernel

theorem checkedPart2Row1256Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1256 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1256 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1256Mark01]; decide +kernel

theorem checkedPart2Row1256Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1256 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1256 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1256Mark02]; decide +kernel

theorem checkedPart2Row1256Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1256 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1256 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1256Mark03]; decide +kernel

theorem checkedPart2Row1256Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1256 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1256 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1256Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1256 : indexedFinalGate seedPart2Row1256 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1256) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1256Mark00, checkedPart2Row1256Mark01, checkedPart2Row1256Mark02, checkedPart2Row1256Mark03, checkedPart2Row1256Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1256

theorem checkedPart2Row1257Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1257 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1257 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1257Mark00]; decide +kernel

theorem checkedPart2Row1257Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1257 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1257 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1257Mark01]; decide +kernel

theorem checkedPart2Row1257Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1257 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1257 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1257Mark02]; decide +kernel

theorem checkedPart2Row1257Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1257 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1257 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1257Mark03]; decide +kernel

theorem checkedPart2Row1257Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1257 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1257 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1257Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1257 : indexedFinalGate seedPart2Row1257 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1257) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1257Mark00, checkedPart2Row1257Mark01, checkedPart2Row1257Mark02, checkedPart2Row1257Mark03, checkedPart2Row1257Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1257

theorem checkedPart2Row1258Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1258 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1258 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1258Mark00]; decide +kernel

theorem checkedPart2Row1258Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1258 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1258 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1258Mark01]; decide +kernel

theorem checkedPart2Row1258Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1258 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1258 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1258Mark02]; decide +kernel

theorem checkedPart2Row1258Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1258 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1258 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1258Mark03]; decide +kernel

theorem checkedPart2Row1258Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1258 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1258 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1258Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1258 : indexedFinalGate seedPart2Row1258 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1258) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1258Mark00, checkedPart2Row1258Mark01, checkedPart2Row1258Mark02, checkedPart2Row1258Mark03, checkedPart2Row1258Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1258

theorem checkedPart2Row1259Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1259 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1259 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1259Mark00]; decide +kernel

theorem checkedPart2Row1259Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1259 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1259 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1259Mark01]; decide +kernel

theorem checkedPart2Row1259Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1259 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1259 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1259Mark02]; decide +kernel

theorem checkedPart2Row1259Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1259 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1259 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1259Mark03]; decide +kernel

theorem checkedPart2Row1259Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1259 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1259 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1259Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1259 : indexedFinalGate seedPart2Row1259 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1259) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1259Mark00, checkedPart2Row1259Mark01, checkedPart2Row1259Mark02, checkedPart2Row1259Mark03, checkedPart2Row1259Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1259

theorem checkedPart2Row1260Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1260 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1260 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1260Mark00]; decide +kernel

theorem checkedPart2Row1260Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1260 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1260 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1260Mark01]; decide +kernel

theorem checkedPart2Row1260Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1260 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1260 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1260Mark02]; decide +kernel

theorem checkedPart2Row1260Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1260 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1260 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1260Mark03]; decide +kernel

theorem checkedPart2Row1260Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1260 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1260 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1260Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1260 : indexedFinalGate seedPart2Row1260 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1260) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1260Mark00, checkedPart2Row1260Mark01, checkedPart2Row1260Mark02, checkedPart2Row1260Mark03, checkedPart2Row1260Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1260

theorem checkedPart2Row1261Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1261 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1261 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1261Mark00]; decide +kernel

theorem checkedPart2Row1261Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1261 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1261 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1261Mark01]; decide +kernel

theorem checkedPart2Row1261Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1261 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1261 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1261Mark02]; decide +kernel

theorem checkedPart2Row1261Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1261 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1261 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1261Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1261 : indexedFinalGate seedPart2Row1261 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1261) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1261Mark00, checkedPart2Row1261Mark01, checkedPart2Row1261Mark02, checkedPart2Row1261Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1261

theorem checkedPart2Row1262Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1262 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1262 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1262Mark00]; decide +kernel

theorem checkedPart2Row1262Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1262 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1262 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1262Mark01]; decide +kernel

theorem checkedPart2Row1262Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1262 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1262 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1262Mark02]; decide +kernel

theorem checkedPart2Row1262Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1262 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1262 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1262Mark03]; decide +kernel

theorem checkedPart2Row1262Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1262 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1262 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1262Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1262 : indexedFinalGate seedPart2Row1262 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1262) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1262Mark00, checkedPart2Row1262Mark01, checkedPart2Row1262Mark02, checkedPart2Row1262Mark03, checkedPart2Row1262Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1262

theorem checkedPart2Row1263Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1263 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1263 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1263Mark00]; decide +kernel

theorem checkedPart2Row1263Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1263 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1263 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1263Mark01]; decide +kernel

theorem checkedPart2Row1263Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1263 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1263 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1263Mark02]; decide +kernel

theorem checkedPart2Row1263Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1263 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1263 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1263Mark03]; decide +kernel

theorem checkedPart2Row1263Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1263 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1263 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1263Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1263 : indexedFinalGate seedPart2Row1263 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1263) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1263Mark00, checkedPart2Row1263Mark01, checkedPart2Row1263Mark02, checkedPart2Row1263Mark03, checkedPart2Row1263Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1263

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
