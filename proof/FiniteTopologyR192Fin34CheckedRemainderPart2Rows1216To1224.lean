module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1216To1224
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1216Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1216 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1216 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1216Mark00]; decide +kernel

theorem checkedPart2Row1216Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1216 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1216 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1216Mark01]; decide +kernel

theorem checkedPart2Row1216Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1216 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1216 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1216Mark02]; decide +kernel

theorem checkedPart2Row1216Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1216 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1216 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1216Mark03]; decide +kernel

theorem checkedPart2Row1216Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1216 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1216 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1216Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1216 : indexedFinalGate seedPart2Row1216 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1216) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1216Mark00, checkedPart2Row1216Mark01, checkedPart2Row1216Mark02, checkedPart2Row1216Mark03, checkedPart2Row1216Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1216

theorem checkedPart2Row1217Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1217 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1217 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1217Mark00]; decide +kernel

theorem checkedPart2Row1217Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1217 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1217 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1217Mark01]; decide +kernel

theorem checkedPart2Row1217Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1217 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1217 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1217Mark02]; decide +kernel

theorem checkedPart2Row1217Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1217 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1217 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1217Mark03]; decide +kernel

theorem checkedPart2Row1217Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1217 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1217 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1217Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1217 : indexedFinalGate seedPart2Row1217 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1217) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1217Mark00, checkedPart2Row1217Mark01, checkedPart2Row1217Mark02, checkedPart2Row1217Mark03, checkedPart2Row1217Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1217

theorem checkedPart2Row1218Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1218 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1218 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1218Mark00]; decide +kernel

theorem checkedPart2Row1218Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1218 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1218 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1218Mark01]; decide +kernel

theorem checkedPart2Row1218Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1218 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1218 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1218Mark02]; decide +kernel

theorem checkedPart2Row1218Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1218 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1218 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1218Mark03]; decide +kernel

theorem checkedPart2Row1218Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1218 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1218 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1218Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1218 : indexedFinalGate seedPart2Row1218 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1218) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1218Mark00, checkedPart2Row1218Mark01, checkedPart2Row1218Mark02, checkedPart2Row1218Mark03, checkedPart2Row1218Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1218

theorem checkedPart2Row1219Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1219 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1219 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1219Mark00]; decide +kernel

theorem checkedPart2Row1219Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1219 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1219 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1219Mark01]; decide +kernel

theorem checkedPart2Row1219Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1219 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1219 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1219Mark02]; decide +kernel

theorem checkedPart2Row1219Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1219 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1219 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1219Mark03]; decide +kernel

theorem checkedPart2Row1219Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1219 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1219 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1219Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1219 : indexedFinalGate seedPart2Row1219 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1219) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1219Mark00, checkedPart2Row1219Mark01, checkedPart2Row1219Mark02, checkedPart2Row1219Mark03, checkedPart2Row1219Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1219

theorem checkedPart2Row1220Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1220 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1220 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1220Mark00]; decide +kernel

theorem checkedPart2Row1220Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1220 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1220 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1220Mark01]; decide +kernel

theorem checkedPart2Row1220Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1220 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1220 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1220Mark02]; decide +kernel

theorem checkedPart2Row1220Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1220 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1220 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1220Mark03]; decide +kernel

theorem checkedPart2Row1220Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1220 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1220 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1220Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1220 : indexedFinalGate seedPart2Row1220 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1220) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1220Mark00, checkedPart2Row1220Mark01, checkedPart2Row1220Mark02, checkedPart2Row1220Mark03, checkedPart2Row1220Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1220

theorem checkedPart2Row1221Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1221 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1221 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1221Mark00]; decide +kernel

theorem checkedPart2Row1221Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1221 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1221 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1221Mark01]; decide +kernel

theorem checkedPart2Row1221Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1221 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1221 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1221Mark02]; decide +kernel

theorem checkedPart2Row1221Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1221 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1221 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1221Mark03]; decide +kernel

theorem checkedPart2Row1221Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1221 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1221 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1221Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1221 : indexedFinalGate seedPart2Row1221 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1221) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1221Mark00, checkedPart2Row1221Mark01, checkedPart2Row1221Mark02, checkedPart2Row1221Mark03, checkedPart2Row1221Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1221

theorem checkedPart2Row1222Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1222 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1222 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1222Mark00]; decide +kernel

theorem checkedPart2Row1222Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1222 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1222 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1222Mark01]; decide +kernel

theorem checkedPart2Row1222Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1222 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1222 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1222Mark02]; decide +kernel

theorem checkedPart2Row1222Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1222 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1222 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1222Mark03]; decide +kernel

theorem checkedPart2Row1222Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1222 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1222 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1222Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1222 : indexedFinalGate seedPart2Row1222 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1222) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1222Mark00, checkedPart2Row1222Mark01, checkedPart2Row1222Mark02, checkedPart2Row1222Mark03, checkedPart2Row1222Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1222

theorem checkedPart2Row1223Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1223 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1223 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1223Mark01]; decide +kernel

theorem checkedPart2Row1223Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1223 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1223 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1223Mark02]; decide +kernel

theorem checkedPart2Row1223Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1223 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1223 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1223Mark03]; decide +kernel

theorem checkedPart2Row1223Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1223 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1223 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1223Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1223 : indexedFinalGate seedPart2Row1223 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1223) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1223Mark01, checkedPart2Row1223Mark02, checkedPart2Row1223Mark03, checkedPart2Row1223Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1223

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
