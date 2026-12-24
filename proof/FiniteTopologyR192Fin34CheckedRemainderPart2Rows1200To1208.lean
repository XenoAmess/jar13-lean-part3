module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1200To1208
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1200Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1200 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1200 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1200Mark00]; decide +kernel

theorem checkedPart2Row1200Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1200 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1200 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1200Mark01]; decide +kernel

theorem checkedPart2Row1200Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1200 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1200 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1200Mark02]; decide +kernel

theorem checkedPart2Row1200Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1200 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1200 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1200Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1200 : indexedFinalGate seedPart2Row1200 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1200) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1200Mark00, checkedPart2Row1200Mark01, checkedPart2Row1200Mark02, checkedPart2Row1200Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1200

theorem checkedPart2Row1201Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1201 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1201 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1201Mark00]; decide +kernel

theorem checkedPart2Row1201Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1201 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1201 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1201Mark01]; decide +kernel

theorem checkedPart2Row1201Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1201 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1201 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1201Mark02]; decide +kernel

theorem checkedPart2Row1201Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1201 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1201 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1201Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1201 : indexedFinalGate seedPart2Row1201 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1201) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1201Mark00, checkedPart2Row1201Mark01, checkedPart2Row1201Mark02, checkedPart2Row1201Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1201

theorem checkedPart2Row1202Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1202 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1202 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1202Mark00]; decide +kernel

theorem checkedPart2Row1202Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1202 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1202 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1202Mark01]; decide +kernel

theorem checkedPart2Row1202Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1202 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1202 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1202Mark02]; decide +kernel

theorem checkedPart2Row1202Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1202 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1202 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1202Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1202 : indexedFinalGate seedPart2Row1202 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1202) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1202Mark00, checkedPart2Row1202Mark01, checkedPart2Row1202Mark02, checkedPart2Row1202Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1202

theorem checkedPart2Row1203Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1203 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1203 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1203Mark00]; decide +kernel

theorem checkedPart2Row1203Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1203 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1203 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1203Mark01]; decide +kernel

theorem checkedPart2Row1203Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1203 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1203 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1203Mark02]; decide +kernel

theorem checkedPart2Row1203Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1203 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1203 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1203Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1203 : indexedFinalGate seedPart2Row1203 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1203) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1203Mark00, checkedPart2Row1203Mark01, checkedPart2Row1203Mark02, checkedPart2Row1203Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1203

theorem checkedPart2Row1204Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1204 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1204 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1204Mark00]; decide +kernel

theorem checkedPart2Row1204Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1204 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1204 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1204Mark01]; decide +kernel

theorem checkedPart2Row1204Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1204 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1204 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1204Mark02]; decide +kernel

theorem checkedPart2Row1204Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1204 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1204 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1204Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1204 : indexedFinalGate seedPart2Row1204 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1204) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1204Mark00, checkedPart2Row1204Mark01, checkedPart2Row1204Mark02, checkedPart2Row1204Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1204

theorem checkedPart2Row1205Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1205 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1205 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1205Mark00]; decide +kernel

theorem checkedPart2Row1205Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1205 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1205 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1205Mark01]; decide +kernel

theorem checkedPart2Row1205Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1205 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1205 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1205Mark02]; decide +kernel

theorem checkedPart2Row1205Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1205 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1205 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1205Mark03]; decide +kernel

theorem checkedPart2Row1205Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1205 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1205 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1205Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1205 : indexedFinalGate seedPart2Row1205 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1205) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1205Mark00, checkedPart2Row1205Mark01, checkedPart2Row1205Mark02, checkedPart2Row1205Mark03, checkedPart2Row1205Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1205

theorem checkedPart2Row1206Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1206 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1206 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1206Mark00]; decide +kernel

theorem checkedPart2Row1206Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1206 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1206 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1206Mark01]; decide +kernel

theorem checkedPart2Row1206Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1206 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1206 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1206Mark02]; decide +kernel

theorem checkedPart2Row1206Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1206 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1206 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1206Mark03]; decide +kernel

theorem checkedPart2Row1206Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1206 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1206 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1206Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1206 : indexedFinalGate seedPart2Row1206 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1206) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1206Mark00, checkedPart2Row1206Mark01, checkedPart2Row1206Mark02, checkedPart2Row1206Mark03, checkedPart2Row1206Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1206

theorem checkedPart2Row1207Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1207 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1207 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1207Mark00]; decide +kernel

theorem checkedPart2Row1207Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1207 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1207 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1207Mark01]; decide +kernel

theorem checkedPart2Row1207Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1207 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1207 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1207Mark02]; decide +kernel

theorem checkedPart2Row1207Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1207 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1207 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1207Mark03]; decide +kernel

theorem checkedPart2Row1207Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1207 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1207 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1207Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1207 : indexedFinalGate seedPart2Row1207 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1207) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1207Mark00, checkedPart2Row1207Mark01, checkedPart2Row1207Mark02, checkedPart2Row1207Mark03, checkedPart2Row1207Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1207

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
