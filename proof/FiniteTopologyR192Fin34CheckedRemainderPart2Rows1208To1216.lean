module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1208To1216
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1208Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1208 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1208 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1208Mark00]; decide +kernel

theorem checkedPart2Row1208Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1208 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1208 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1208Mark01]; decide +kernel

theorem checkedPart2Row1208Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1208 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1208 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1208Mark02]; decide +kernel

theorem checkedPart2Row1208Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1208 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1208 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1208Mark03]; decide +kernel

theorem checkedPart2Row1208Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1208 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1208 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1208Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1208 : indexedFinalGate seedPart2Row1208 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1208) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1208Mark00, checkedPart2Row1208Mark01, checkedPart2Row1208Mark02, checkedPart2Row1208Mark03, checkedPart2Row1208Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1208

theorem checkedPart2Row1209Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1209 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1209 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1209Mark00]; decide +kernel

theorem checkedPart2Row1209Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1209 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1209 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1209Mark01]; decide +kernel

theorem checkedPart2Row1209Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1209 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1209 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1209Mark02]; decide +kernel

theorem checkedPart2Row1209Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1209 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1209 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1209Mark03]; decide +kernel

theorem checkedPart2Row1209Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1209 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1209 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1209Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1209 : indexedFinalGate seedPart2Row1209 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1209) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1209Mark00, checkedPart2Row1209Mark01, checkedPart2Row1209Mark02, checkedPart2Row1209Mark03, checkedPart2Row1209Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1209

theorem checkedPart2Row1210Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1210 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1210 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1210Mark00]; decide +kernel

theorem checkedPart2Row1210Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1210 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1210 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1210Mark01]; decide +kernel

theorem checkedPart2Row1210Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1210 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1210 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1210Mark02]; decide +kernel

theorem checkedPart2Row1210Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1210 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1210 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1210Mark03]; decide +kernel

theorem checkedPart2Row1210Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1210 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1210 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1210Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1210 : indexedFinalGate seedPart2Row1210 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1210) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1210Mark00, checkedPart2Row1210Mark01, checkedPart2Row1210Mark02, checkedPart2Row1210Mark03, checkedPart2Row1210Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1210

theorem checkedPart2Row1211Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1211 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1211 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1211Mark00]; decide +kernel

theorem checkedPart2Row1211Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1211 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1211 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1211Mark01]; decide +kernel

theorem checkedPart2Row1211Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1211 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1211 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1211Mark02]; decide +kernel

theorem checkedPart2Row1211Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1211 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1211 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1211Mark03]; decide +kernel

theorem checkedPart2Row1211Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1211 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1211 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1211Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1211 : indexedFinalGate seedPart2Row1211 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1211) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1211Mark00, checkedPart2Row1211Mark01, checkedPart2Row1211Mark02, checkedPart2Row1211Mark03, checkedPart2Row1211Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1211

theorem checkedPart2Row1212Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1212 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1212 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1212Mark00]; decide +kernel

theorem checkedPart2Row1212Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1212 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1212 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1212Mark01]; decide +kernel

theorem checkedPart2Row1212Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1212 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1212 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1212Mark02]; decide +kernel

theorem checkedPart2Row1212Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1212 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1212 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1212Mark03]; decide +kernel

theorem checkedPart2Row1212Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1212 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1212 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1212Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1212 : indexedFinalGate seedPart2Row1212 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1212) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1212Mark00, checkedPart2Row1212Mark01, checkedPart2Row1212Mark02, checkedPart2Row1212Mark03, checkedPart2Row1212Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1212

theorem checkedPart2Row1213Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1213 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1213 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1213Mark00]; decide +kernel

theorem checkedPart2Row1213Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1213 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1213 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1213Mark01]; decide +kernel

theorem checkedPart2Row1213Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1213 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1213 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1213Mark02]; decide +kernel

theorem checkedPart2Row1213Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1213 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1213 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1213Mark03]; decide +kernel

theorem checkedPart2Row1213Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1213 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1213 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1213Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1213 : indexedFinalGate seedPart2Row1213 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1213) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1213Mark00, checkedPart2Row1213Mark01, checkedPart2Row1213Mark02, checkedPart2Row1213Mark03, checkedPart2Row1213Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1213

theorem checkedPart2Row1214Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1214 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1214 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1214Mark00]; decide +kernel

theorem checkedPart2Row1214Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1214 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1214 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1214Mark01]; decide +kernel

theorem checkedPart2Row1214Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1214 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1214 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1214Mark02]; decide +kernel

theorem checkedPart2Row1214Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1214 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1214 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1214Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1214 : indexedFinalGate seedPart2Row1214 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1214) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1214Mark00, checkedPart2Row1214Mark01, checkedPart2Row1214Mark02, checkedPart2Row1214Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1214

theorem checkedPart2Row1215Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1215 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1215 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1215Mark00]; decide +kernel

theorem checkedPart2Row1215Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1215 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1215 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1215Mark01]; decide +kernel

theorem checkedPart2Row1215Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1215 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1215 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1215Mark02]; decide +kernel

theorem checkedPart2Row1215Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1215 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1215 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1215Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1215 : indexedFinalGate seedPart2Row1215 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1215) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1215Mark00, checkedPart2Row1215Mark01, checkedPart2Row1215Mark02, checkedPart2Row1215Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1215

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
