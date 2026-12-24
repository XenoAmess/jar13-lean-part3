module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0192To0200
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0192Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0192 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0192 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0192Mark00]; decide +kernel

theorem checkedPart1Row0192Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0192 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0192 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0192Mark01]; decide +kernel

theorem checkedPart1Row0192Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0192 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0192 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0192Mark02]; decide +kernel

theorem checkedPart1Row0192Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0192 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0192 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0192Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0192 : indexedFinalGate seedPart1Row0192 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0192) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0192Mark00, checkedPart1Row0192Mark01, checkedPart1Row0192Mark02, checkedPart1Row0192Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0192

theorem checkedPart1Row0193Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0193 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0193 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0193Mark00]; decide +kernel

theorem checkedPart1Row0193Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0193 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0193 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0193Mark01]; decide +kernel

theorem checkedPart1Row0193Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0193 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0193 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0193Mark02]; decide +kernel

theorem checkedPart1Row0193Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0193 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0193 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0193Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0193 : indexedFinalGate seedPart1Row0193 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0193) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0193Mark00, checkedPart1Row0193Mark01, checkedPart1Row0193Mark02, checkedPart1Row0193Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0193

theorem checkedPart1Row0194Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0194 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0194 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0194Mark00]; decide +kernel

theorem checkedPart1Row0194Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0194 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0194 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0194Mark01]; decide +kernel

theorem checkedPart1Row0194Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0194 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0194 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0194Mark02]; decide +kernel

theorem checkedPart1Row0194Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0194 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0194 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0194Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0194 : indexedFinalGate seedPart1Row0194 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0194) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0194Mark00, checkedPart1Row0194Mark01, checkedPart1Row0194Mark02, checkedPart1Row0194Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0194

theorem checkedPart1Row0195Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0195 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0195 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0195Mark00]; decide +kernel

theorem checkedPart1Row0195Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0195 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0195 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0195Mark01]; decide +kernel

theorem checkedPart1Row0195Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0195 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0195 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0195Mark02]; decide +kernel

theorem checkedPart1Row0195Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0195 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0195 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0195Mark03]; decide +kernel

theorem checkedPart1Row0195Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0195 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0195 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0195Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0195 : indexedFinalGate seedPart1Row0195 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0195) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0195Mark00, checkedPart1Row0195Mark01, checkedPart1Row0195Mark02, checkedPart1Row0195Mark03, checkedPart1Row0195Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0195

theorem checkedPart1Row0196Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0196 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0196 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0196Mark00]; decide +kernel

theorem checkedPart1Row0196Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0196 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0196 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0196Mark01]; decide +kernel

theorem checkedPart1Row0196Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0196 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0196 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0196Mark02]; decide +kernel

theorem checkedPart1Row0196Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0196 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0196 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0196Mark03]; decide +kernel

theorem checkedPart1Row0196Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0196 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0196 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0196Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0196 : indexedFinalGate seedPart1Row0196 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0196) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0196Mark00, checkedPart1Row0196Mark01, checkedPart1Row0196Mark02, checkedPart1Row0196Mark03, checkedPart1Row0196Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0196

theorem checkedPart1Row0197Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0197 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0197 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0197Mark00]; decide +kernel

theorem checkedPart1Row0197Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0197 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0197 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0197Mark01]; decide +kernel

theorem checkedPart1Row0197Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0197 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0197 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0197Mark02]; decide +kernel

theorem checkedPart1Row0197Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0197 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0197 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0197Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0197 : indexedFinalGate seedPart1Row0197 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0197) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0197Mark00, checkedPart1Row0197Mark01, checkedPart1Row0197Mark02, checkedPart1Row0197Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0197

theorem checkedPart1Row0198Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0198 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0198 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0198Mark00]; decide +kernel

theorem checkedPart1Row0198Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0198 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0198 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0198Mark01]; decide +kernel

theorem checkedPart1Row0198Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0198 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0198 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0198Mark02]; decide +kernel

theorem checkedPart1Row0198Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0198 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0198 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0198Mark03]; decide +kernel

theorem checkedPart1Row0198Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0198 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0198 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0198Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0198 : indexedFinalGate seedPart1Row0198 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0198) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0198Mark00, checkedPart1Row0198Mark01, checkedPart1Row0198Mark02, checkedPart1Row0198Mark03, checkedPart1Row0198Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0198

theorem checkedPart1Row0199Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0199 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0199 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0199Mark00]; decide +kernel

theorem checkedPart1Row0199Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0199 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0199 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0199Mark01]; decide +kernel

theorem checkedPart1Row0199Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0199 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0199 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0199Mark02]; decide +kernel

theorem checkedPart1Row0199Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0199 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0199 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0199Mark03]; decide +kernel

theorem checkedPart1Row0199Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0199 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0199 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0199Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0199 : indexedFinalGate seedPart1Row0199 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0199) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0199Mark00, checkedPart1Row0199Mark01, checkedPart1Row0199Mark02, checkedPart1Row0199Mark03, checkedPart1Row0199Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0199

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
