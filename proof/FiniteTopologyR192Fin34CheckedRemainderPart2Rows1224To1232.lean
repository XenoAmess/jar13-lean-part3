module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1224To1232
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1224Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1224 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1224 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1224Mark00]; decide +kernel

theorem checkedPart2Row1224Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1224 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1224 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1224Mark01]; decide +kernel

theorem checkedPart2Row1224Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1224 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1224 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1224Mark02]; decide +kernel

theorem checkedPart2Row1224Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1224 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1224 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1224Mark03]; decide +kernel

theorem checkedPart2Row1224Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1224 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1224 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1224Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1224 : indexedFinalGate seedPart2Row1224 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1224) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1224Mark00, checkedPart2Row1224Mark01, checkedPart2Row1224Mark02, checkedPart2Row1224Mark03, checkedPart2Row1224Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1224

theorem checkedPart2Row1225Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1225 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1225 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1225Mark00]; decide +kernel

theorem checkedPart2Row1225Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1225 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1225 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1225Mark01]; decide +kernel

theorem checkedPart2Row1225Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1225 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1225 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1225Mark02]; decide +kernel

theorem checkedPart2Row1225Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1225 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1225 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1225Mark03]; decide +kernel

theorem checkedPart2Row1225Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1225 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1225 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1225Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1225 : indexedFinalGate seedPart2Row1225 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1225) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1225Mark00, checkedPart2Row1225Mark01, checkedPart2Row1225Mark02, checkedPart2Row1225Mark03, checkedPart2Row1225Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1225

theorem checkedPart2Row1226Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1226 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1226 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1226Mark00]; decide +kernel

theorem checkedPart2Row1226Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1226 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1226 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1226Mark01]; decide +kernel

theorem checkedPart2Row1226Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1226 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1226 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1226Mark02]; decide +kernel

theorem checkedPart2Row1226Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1226 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1226 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1226Mark03]; decide +kernel

theorem checkedPart2Row1226Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1226 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1226 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1226Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1226 : indexedFinalGate seedPart2Row1226 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1226) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1226Mark00, checkedPart2Row1226Mark01, checkedPart2Row1226Mark02, checkedPart2Row1226Mark03, checkedPart2Row1226Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1226

theorem checkedPart2Row1227Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1227 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1227 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1227Mark00]; decide +kernel

theorem checkedPart2Row1227Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1227 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1227 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1227Mark01]; decide +kernel

theorem checkedPart2Row1227Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1227 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1227 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1227Mark02]; decide +kernel

theorem checkedPart2Row1227Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1227 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1227 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1227Mark03]; decide +kernel

theorem checkedPart2Row1227Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1227 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1227 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1227Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1227 : indexedFinalGate seedPart2Row1227 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1227) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1227Mark00, checkedPart2Row1227Mark01, checkedPart2Row1227Mark02, checkedPart2Row1227Mark03, checkedPart2Row1227Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1227

theorem checkedPart2Row1228Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1228 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1228 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1228Mark00]; decide +kernel

theorem checkedPart2Row1228Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1228 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1228 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1228Mark01]; decide +kernel

theorem checkedPart2Row1228Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1228 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1228 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1228Mark02]; decide +kernel

theorem checkedPart2Row1228Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1228 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1228 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1228Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1228 : indexedFinalGate seedPart2Row1228 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1228) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1228Mark00, checkedPart2Row1228Mark01, checkedPart2Row1228Mark02, checkedPart2Row1228Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1228

theorem checkedPart2Row1229Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1229 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1229 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1229Mark00]; decide +kernel

theorem checkedPart2Row1229Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1229 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1229 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1229Mark01]; decide +kernel

theorem checkedPart2Row1229Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1229 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1229 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1229Mark02]; decide +kernel

theorem checkedPart2Row1229Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1229 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1229 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1229Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1229 : indexedFinalGate seedPart2Row1229 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1229) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1229Mark00, checkedPart2Row1229Mark01, checkedPart2Row1229Mark02, checkedPart2Row1229Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1229

theorem checkedPart2Row1230Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1230 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1230 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1230Mark00]; decide +kernel

theorem checkedPart2Row1230Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1230 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1230 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1230Mark01]; decide +kernel

theorem checkedPart2Row1230Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1230 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1230 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1230Mark02]; decide +kernel

theorem checkedPart2Row1230Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1230 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1230 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1230Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1230 : indexedFinalGate seedPart2Row1230 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1230) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1230Mark00, checkedPart2Row1230Mark01, checkedPart2Row1230Mark02, checkedPart2Row1230Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1230

theorem checkedPart2Row1231Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1231 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1231 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1231Mark00]; decide +kernel

theorem checkedPart2Row1231Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1231 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1231 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1231Mark01]; decide +kernel

theorem checkedPart2Row1231Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1231 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1231 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1231Mark02]; decide +kernel

theorem checkedPart2Row1231Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1231 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1231 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1231Mark03]; decide +kernel

theorem checkedPart2Row1231Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1231 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1231 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1231Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1231 : indexedFinalGate seedPart2Row1231 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1231) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1231Mark00, checkedPart2Row1231Mark01, checkedPart2Row1231Mark02, checkedPart2Row1231Mark03, checkedPart2Row1231Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1231

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
