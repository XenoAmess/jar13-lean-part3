module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1176To1184
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1176Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1176 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1176 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1176Mark00]; decide +kernel

theorem checkedPart2Row1176Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1176 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1176 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1176Mark01]; decide +kernel

theorem checkedPart2Row1176Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1176 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1176 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1176Mark02]; decide +kernel

theorem checkedPart2Row1176Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1176 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1176 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1176Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1176 : indexedFinalGate seedPart2Row1176 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1176) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1176Mark00, checkedPart2Row1176Mark01, checkedPart2Row1176Mark02, checkedPart2Row1176Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1176

theorem checkedPart2Row1177Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1177 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1177 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1177Mark00]; decide +kernel

theorem checkedPart2Row1177Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1177 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1177 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1177Mark01]; decide +kernel

theorem checkedPart2Row1177Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1177 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1177 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1177Mark02]; decide +kernel

theorem checkedPart2Row1177Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1177 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1177 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1177Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1177 : indexedFinalGate seedPart2Row1177 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1177) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1177Mark00, checkedPart2Row1177Mark01, checkedPart2Row1177Mark02, checkedPart2Row1177Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1177

theorem checkedPart2Row1178Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1178 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1178 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1178Mark00]; decide +kernel

theorem checkedPart2Row1178Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1178 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1178 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1178Mark01]; decide +kernel

theorem checkedPart2Row1178Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1178 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1178 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1178Mark02]; decide +kernel

theorem checkedPart2Row1178Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1178 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1178 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1178Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1178 : indexedFinalGate seedPart2Row1178 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1178) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1178Mark00, checkedPart2Row1178Mark01, checkedPart2Row1178Mark02, checkedPart2Row1178Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1178

theorem checkedPart2Row1179Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1179 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1179 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1179Mark00]; decide +kernel

theorem checkedPart2Row1179Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1179 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1179 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1179Mark01]; decide +kernel

theorem checkedPart2Row1179Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1179 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1179 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1179Mark02]; decide +kernel

theorem checkedPart2Row1179Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1179 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1179 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1179Mark03]; decide +kernel

theorem checkedPart2Row1179Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1179 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1179 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1179Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1179 : indexedFinalGate seedPart2Row1179 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1179) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1179Mark00, checkedPart2Row1179Mark01, checkedPart2Row1179Mark02, checkedPart2Row1179Mark03, checkedPart2Row1179Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1179

theorem checkedPart2Row1180Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1180 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1180 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1180Mark00]; decide +kernel

theorem checkedPart2Row1180Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1180 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1180 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1180Mark01]; decide +kernel

theorem checkedPart2Row1180Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1180 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1180 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1180Mark02]; decide +kernel

theorem checkedPart2Row1180Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1180 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1180 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1180Mark03]; decide +kernel

theorem checkedPart2Row1180Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1180 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1180 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1180Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1180 : indexedFinalGate seedPart2Row1180 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1180) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1180Mark00, checkedPart2Row1180Mark01, checkedPart2Row1180Mark02, checkedPart2Row1180Mark03, checkedPart2Row1180Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1180

theorem checkedPart2Row1181Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1181 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1181 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1181Mark00]; decide +kernel

theorem checkedPart2Row1181Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1181 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1181 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1181Mark01]; decide +kernel

theorem checkedPart2Row1181Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1181 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1181 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1181Mark02]; decide +kernel

theorem checkedPart2Row1181Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1181 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1181 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1181Mark03]; decide +kernel

theorem checkedPart2Row1181Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1181 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1181 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1181Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1181 : indexedFinalGate seedPart2Row1181 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1181) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1181Mark00, checkedPart2Row1181Mark01, checkedPart2Row1181Mark02, checkedPart2Row1181Mark03, checkedPart2Row1181Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1181

theorem checkedPart2Row1182Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1182 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1182 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1182Mark00]; decide +kernel

theorem checkedPart2Row1182Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1182 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1182 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1182Mark01]; decide +kernel

theorem checkedPart2Row1182Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1182 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1182 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1182Mark02]; decide +kernel

theorem checkedPart2Row1182Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1182 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1182 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1182Mark03]; decide +kernel

theorem checkedPart2Row1182Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1182 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1182 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1182Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1182 : indexedFinalGate seedPart2Row1182 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1182) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1182Mark00, checkedPart2Row1182Mark01, checkedPart2Row1182Mark02, checkedPart2Row1182Mark03, checkedPart2Row1182Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1182

theorem checkedPart2Row1183Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1183 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1183 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1183Mark00]; decide +kernel

theorem checkedPart2Row1183Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1183 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1183 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1183Mark01]; decide +kernel

theorem checkedPart2Row1183Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1183 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1183 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1183Mark02]; decide +kernel

theorem checkedPart2Row1183Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1183 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1183 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1183Mark03]; decide +kernel

theorem checkedPart2Row1183Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1183 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1183 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1183Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1183 : indexedFinalGate seedPart2Row1183 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1183) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1183Mark00, checkedPart2Row1183Mark01, checkedPart2Row1183Mark02, checkedPart2Row1183Mark03, checkedPart2Row1183Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1183

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
