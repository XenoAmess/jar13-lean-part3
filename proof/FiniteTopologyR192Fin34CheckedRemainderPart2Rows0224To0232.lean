module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0224To0232
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0224Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0224 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0224 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0224Mark00]; decide +kernel

theorem checkedPart2Row0224Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0224 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0224 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0224Mark01]; decide +kernel

theorem checkedPart2Row0224Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0224 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0224 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0224Mark02]; decide +kernel

theorem checkedPart2Row0224Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0224 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0224 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0224Mark03]; decide +kernel

theorem checkedPart2Row0224Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0224 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0224 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0224Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0224 : indexedFinalGate seedPart2Row0224 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0224) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0224Mark00, checkedPart2Row0224Mark01, checkedPart2Row0224Mark02, checkedPart2Row0224Mark03, checkedPart2Row0224Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0224

theorem checkedPart2Row0225Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0225 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0225 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0225Mark00]; decide +kernel

theorem checkedPart2Row0225Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0225 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0225 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0225Mark01]; decide +kernel

theorem checkedPart2Row0225Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0225 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0225 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0225Mark02]; decide +kernel

theorem checkedPart2Row0225Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0225 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0225 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0225Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0225 : indexedFinalGate seedPart2Row0225 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0225) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0225Mark00, checkedPart2Row0225Mark01, checkedPart2Row0225Mark02, checkedPart2Row0225Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0225

theorem checkedPart2Row0226Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0226 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0226 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0226Mark00]; decide +kernel

theorem checkedPart2Row0226Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0226 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0226 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0226Mark01]; decide +kernel

theorem checkedPart2Row0226Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0226 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0226 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0226Mark02]; decide +kernel

theorem checkedPart2Row0226Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0226 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0226 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0226Mark03]; decide +kernel

theorem checkedPart2Row0226Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0226 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0226 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0226Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0226 : indexedFinalGate seedPart2Row0226 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0226) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0226Mark00, checkedPart2Row0226Mark01, checkedPart2Row0226Mark02, checkedPart2Row0226Mark03, checkedPart2Row0226Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0226

theorem checkedPart2Row0227Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0227 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0227 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0227Mark00]; decide +kernel

theorem checkedPart2Row0227Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0227 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0227 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0227Mark01]; decide +kernel

theorem checkedPart2Row0227Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0227 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0227 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0227Mark02]; decide +kernel

theorem checkedPart2Row0227Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0227 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0227 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0227Mark03]; decide +kernel

theorem checkedPart2Row0227Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0227 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0227 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0227Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0227 : indexedFinalGate seedPart2Row0227 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0227) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0227Mark00, checkedPart2Row0227Mark01, checkedPart2Row0227Mark02, checkedPart2Row0227Mark03, checkedPart2Row0227Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0227

theorem checkedPart2Row0228Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0228 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0228 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0228Mark00]; decide +kernel

theorem checkedPart2Row0228Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0228 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0228 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0228Mark01]; decide +kernel

theorem checkedPart2Row0228Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0228 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0228 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0228Mark02]; decide +kernel

theorem checkedPart2Row0228Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0228 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0228 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0228Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0228 : indexedFinalGate seedPart2Row0228 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0228) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0228Mark00, checkedPart2Row0228Mark01, checkedPart2Row0228Mark02, checkedPart2Row0228Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0228

theorem checkedPart2Row0229Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0229 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0229 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0229Mark00]; decide +kernel

theorem checkedPart2Row0229Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0229 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0229 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0229Mark01]; decide +kernel

theorem checkedPart2Row0229Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0229 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0229 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0229Mark02]; decide +kernel

theorem checkedPart2Row0229Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0229 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0229 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0229Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0229 : indexedFinalGate seedPart2Row0229 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0229) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0229Mark00, checkedPart2Row0229Mark01, checkedPart2Row0229Mark02, checkedPart2Row0229Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0229

theorem checkedPart2Row0230Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0230 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0230 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0230Mark00]; decide +kernel

theorem checkedPart2Row0230Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0230 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0230 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0230Mark01]; decide +kernel

theorem checkedPart2Row0230Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0230 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0230 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0230Mark02]; decide +kernel

theorem checkedPart2Row0230Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0230 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0230 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0230Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0230 : indexedFinalGate seedPart2Row0230 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0230) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0230Mark00, checkedPart2Row0230Mark01, checkedPart2Row0230Mark02, checkedPart2Row0230Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0230

theorem checkedPart2Row0231Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0231 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0231 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0231Mark00]; decide +kernel

theorem checkedPart2Row0231Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0231 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0231 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0231Mark01]; decide +kernel

theorem checkedPart2Row0231Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0231 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0231 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0231Mark02]; decide +kernel

theorem checkedPart2Row0231Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0231 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0231 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0231Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0231 : indexedFinalGate seedPart2Row0231 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0231) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0231Mark00, checkedPart2Row0231Mark01, checkedPart2Row0231Mark02, checkedPart2Row0231Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0231

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
