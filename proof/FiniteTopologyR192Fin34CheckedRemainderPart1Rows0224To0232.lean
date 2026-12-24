module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0224To0232
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0224Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0224 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0224 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0224Mark00]; decide +kernel

theorem checkedPart1Row0224Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0224 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0224 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0224Mark01]; decide +kernel

theorem checkedPart1Row0224Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0224 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0224 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0224Mark02]; decide +kernel

theorem checkedPart1Row0224Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0224 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0224 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0224Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0224 : indexedFinalGate seedPart1Row0224 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0224) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0224Mark00, checkedPart1Row0224Mark01, checkedPart1Row0224Mark02, checkedPart1Row0224Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0224

theorem checkedPart1Row0225Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0225 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0225 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0225Mark00]; decide +kernel

theorem checkedPart1Row0225Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0225 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0225 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0225Mark01]; decide +kernel

theorem checkedPart1Row0225Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0225 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0225 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0225Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0225 : indexedFinalGate seedPart1Row0225 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0225) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0225Mark00, checkedPart1Row0225Mark01, checkedPart1Row0225Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0225

theorem checkedPart1Row0226Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0226 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0226 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0226Mark00]; decide +kernel

theorem checkedPart1Row0226Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0226 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0226 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0226Mark01]; decide +kernel

theorem checkedPart1Row0226Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0226 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0226 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0226Mark02]; decide +kernel

theorem checkedPart1Row0226Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0226 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0226 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0226Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0226 : indexedFinalGate seedPart1Row0226 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0226) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0226Mark00, checkedPart1Row0226Mark01, checkedPart1Row0226Mark02, checkedPart1Row0226Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0226

theorem checkedPart1Row0227Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0227 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0227 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0227Mark00]; decide +kernel

theorem checkedPart1Row0227Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0227 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0227 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0227Mark01]; decide +kernel

theorem checkedPart1Row0227Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0227 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0227 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0227Mark02]; decide +kernel

theorem checkedPart1Row0227Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0227 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0227 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0227Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0227 : indexedFinalGate seedPart1Row0227 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0227) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0227Mark00, checkedPart1Row0227Mark01, checkedPart1Row0227Mark02, checkedPart1Row0227Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0227

theorem checkedPart1Row0228Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0228 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0228 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0228Mark00]; decide +kernel

theorem checkedPart1Row0228Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0228 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0228 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0228Mark01]; decide +kernel

theorem checkedPart1Row0228Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0228 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0228 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0228Mark02]; decide +kernel

theorem checkedPart1Row0228Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0228 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0228 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0228Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0228 : indexedFinalGate seedPart1Row0228 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0228) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0228Mark00, checkedPart1Row0228Mark01, checkedPart1Row0228Mark02, checkedPart1Row0228Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0228

theorem checkedPart1Row0229Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0229 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0229 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0229Mark00]; decide +kernel

theorem checkedPart1Row0229Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0229 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0229 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0229Mark01]; decide +kernel

theorem checkedPart1Row0229Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0229 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0229 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0229Mark02]; decide +kernel

theorem checkedPart1Row0229Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0229 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0229 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0229Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0229 : indexedFinalGate seedPart1Row0229 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0229) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0229Mark00, checkedPart1Row0229Mark01, checkedPart1Row0229Mark02, checkedPart1Row0229Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0229

theorem checkedPart1Row0230Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0230 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0230 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0230Mark00]; decide +kernel

theorem checkedPart1Row0230Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0230 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0230 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0230Mark01]; decide +kernel

theorem checkedPart1Row0230Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0230 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0230 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0230Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0230 : indexedFinalGate seedPart1Row0230 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0230) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0230Mark00, checkedPart1Row0230Mark01, checkedPart1Row0230Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0230

theorem checkedPart1Row0231Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0231 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0231 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0231Mark00]; decide +kernel

theorem checkedPart1Row0231Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0231 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0231 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0231Mark01]; decide +kernel

theorem checkedPart1Row0231Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0231 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0231 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0231Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0231 : indexedFinalGate seedPart1Row0231 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0231) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0231Mark00, checkedPart1Row0231Mark01, checkedPart1Row0231Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0231

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
