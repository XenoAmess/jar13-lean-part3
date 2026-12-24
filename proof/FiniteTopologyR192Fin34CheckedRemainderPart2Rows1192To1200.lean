module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1192To1200
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1192Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1192 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1192 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1192Mark00]; decide +kernel

theorem checkedPart2Row1192Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1192 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1192 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1192Mark01]; decide +kernel

theorem checkedPart2Row1192Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1192 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1192 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1192Mark02]; decide +kernel

theorem checkedPart2Row1192Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1192 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1192 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1192Mark03]; decide +kernel

theorem checkedPart2Row1192Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1192 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1192 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1192Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1192 : indexedFinalGate seedPart2Row1192 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1192) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1192Mark00, checkedPart2Row1192Mark01, checkedPart2Row1192Mark02, checkedPart2Row1192Mark03, checkedPart2Row1192Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1192

theorem checkedPart2Row1193Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1193 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1193 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1193Mark01]; decide +kernel

theorem checkedPart2Row1193Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1193 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1193 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1193Mark02]; decide +kernel

theorem checkedPart2Row1193Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1193 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1193 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1193Mark03]; decide +kernel

theorem checkedPart2Row1193Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1193 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1193 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1193Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1193 : indexedFinalGate seedPart2Row1193 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1193) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1193Mark01, checkedPart2Row1193Mark02, checkedPart2Row1193Mark03, checkedPart2Row1193Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1193

theorem checkedPart2Row1194Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1194 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1194 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1194Mark00]; decide +kernel

theorem checkedPart2Row1194Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1194 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1194 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1194Mark01]; decide +kernel

theorem checkedPart2Row1194Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1194 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1194 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1194Mark02]; decide +kernel

theorem checkedPart2Row1194Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1194 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1194 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1194Mark03]; decide +kernel

theorem checkedPart2Row1194Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1194 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1194 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1194Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1194 : indexedFinalGate seedPart2Row1194 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1194) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1194Mark00, checkedPart2Row1194Mark01, checkedPart2Row1194Mark02, checkedPart2Row1194Mark03, checkedPart2Row1194Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1194

theorem checkedPart2Row1195Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1195 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1195 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1195Mark00]; decide +kernel

theorem checkedPart2Row1195Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1195 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1195 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1195Mark01]; decide +kernel

theorem checkedPart2Row1195Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1195 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1195 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1195Mark02]; decide +kernel

theorem checkedPart2Row1195Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1195 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1195 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1195Mark03]; decide +kernel

theorem checkedPart2Row1195Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1195 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1195 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1195Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1195 : indexedFinalGate seedPart2Row1195 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1195) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1195Mark00, checkedPart2Row1195Mark01, checkedPart2Row1195Mark02, checkedPart2Row1195Mark03, checkedPart2Row1195Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1195

theorem checkedPart2Row1196Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1196 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1196 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1196Mark00]; decide +kernel

theorem checkedPart2Row1196Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1196 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1196 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1196Mark01]; decide +kernel

theorem checkedPart2Row1196Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1196 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1196 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1196Mark02]; decide +kernel

theorem checkedPart2Row1196Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1196 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1196 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1196Mark03]; decide +kernel

theorem checkedPart2Row1196Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1196 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1196 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1196Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1196 : indexedFinalGate seedPart2Row1196 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1196) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1196Mark00, checkedPart2Row1196Mark01, checkedPart2Row1196Mark02, checkedPart2Row1196Mark03, checkedPart2Row1196Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1196

theorem checkedPart2Row1197Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1197 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1197 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1197Mark00]; decide +kernel

theorem checkedPart2Row1197Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1197 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1197 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1197Mark01]; decide +kernel

theorem checkedPart2Row1197Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1197 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1197 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1197Mark02]; decide +kernel

theorem checkedPart2Row1197Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1197 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1197 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1197Mark03]; decide +kernel

theorem checkedPart2Row1197Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1197 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1197 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1197Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1197 : indexedFinalGate seedPart2Row1197 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1197) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1197Mark00, checkedPart2Row1197Mark01, checkedPart2Row1197Mark02, checkedPart2Row1197Mark03, checkedPart2Row1197Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1197

theorem checkedPart2Row1198Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1198 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1198 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1198Mark00]; decide +kernel

theorem checkedPart2Row1198Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1198 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1198 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1198Mark01]; decide +kernel

theorem checkedPart2Row1198Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1198 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1198 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1198Mark02]; decide +kernel

theorem checkedPart2Row1198Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1198 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1198 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1198Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1198 : indexedFinalGate seedPart2Row1198 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1198) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1198Mark00, checkedPart2Row1198Mark01, checkedPart2Row1198Mark02, checkedPart2Row1198Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1198

theorem checkedPart2Row1199Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1199 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1199 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1199Mark00]; decide +kernel

theorem checkedPart2Row1199Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1199 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1199 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1199Mark01]; decide +kernel

theorem checkedPart2Row1199Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1199 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1199 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1199Mark02]; decide +kernel

theorem checkedPart2Row1199Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1199 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1199 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1199Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1199 : indexedFinalGate seedPart2Row1199 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1199) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1199Mark00, checkedPart2Row1199Mark01, checkedPart2Row1199Mark02, checkedPart2Row1199Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1199

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
