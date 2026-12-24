module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0160To0168
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0160Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0160 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0160 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0160Mark00]; decide +kernel

theorem checkedPart2Row0160Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0160 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0160 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0160Mark01]; decide +kernel

theorem checkedPart2Row0160Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0160 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0160 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0160Mark02]; decide +kernel

theorem checkedPart2Row0160Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0160 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0160 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0160Mark03]; decide +kernel

theorem checkedPart2Row0160Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0160 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0160 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0160Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0160 : indexedFinalGate seedPart2Row0160 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0160) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0160Mark00, checkedPart2Row0160Mark01, checkedPart2Row0160Mark02, checkedPart2Row0160Mark03, checkedPart2Row0160Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0160

theorem checkedPart2Row0161Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0161 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0161 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0161Mark00]; decide +kernel

theorem checkedPart2Row0161Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0161 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0161 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0161Mark01]; decide +kernel

theorem checkedPart2Row0161Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0161 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0161 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0161Mark02]; decide +kernel

theorem checkedPart2Row0161Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0161 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0161 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0161Mark03]; decide +kernel

theorem checkedPart2Row0161Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0161 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0161 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0161Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0161 : indexedFinalGate seedPart2Row0161 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0161) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0161Mark00, checkedPart2Row0161Mark01, checkedPart2Row0161Mark02, checkedPart2Row0161Mark03, checkedPart2Row0161Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0161

theorem checkedPart2Row0162Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0162 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0162 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0162Mark00]; decide +kernel

theorem checkedPart2Row0162Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0162 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0162 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0162Mark01]; decide +kernel

theorem checkedPart2Row0162Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0162 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0162 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0162Mark02]; decide +kernel

theorem checkedPart2Row0162Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0162 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0162 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0162Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0162 : indexedFinalGate seedPart2Row0162 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0162) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0162Mark00, checkedPart2Row0162Mark01, checkedPart2Row0162Mark02, checkedPart2Row0162Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0162

theorem checkedPart2Row0163Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0163 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0163 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0163Mark00]; decide +kernel

theorem checkedPart2Row0163Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0163 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0163 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0163Mark01]; decide +kernel

theorem checkedPart2Row0163Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0163 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0163 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0163Mark02]; decide +kernel

theorem checkedPart2Row0163Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0163 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0163 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0163Mark03]; decide +kernel

theorem checkedPart2Row0163Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0163 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0163 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0163Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0163 : indexedFinalGate seedPart2Row0163 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0163) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0163Mark00, checkedPart2Row0163Mark01, checkedPart2Row0163Mark02, checkedPart2Row0163Mark03, checkedPart2Row0163Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0163

theorem checkedPart2Row0164Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0164 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0164 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0164Mark00]; decide +kernel

theorem checkedPart2Row0164Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0164 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0164 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0164Mark01]; decide +kernel

theorem checkedPart2Row0164Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0164 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0164 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0164Mark02]; decide +kernel

theorem checkedPart2Row0164Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0164 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0164 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0164Mark03]; decide +kernel

theorem checkedPart2Row0164Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0164 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0164 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0164Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0164 : indexedFinalGate seedPart2Row0164 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0164) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0164Mark00, checkedPart2Row0164Mark01, checkedPart2Row0164Mark02, checkedPart2Row0164Mark03, checkedPart2Row0164Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0164

theorem checkedPart2Row0165Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0165 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0165 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0165Mark00]; decide +kernel

theorem checkedPart2Row0165Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0165 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0165 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0165Mark01]; decide +kernel

theorem checkedPart2Row0165Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0165 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0165 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0165Mark02]; decide +kernel

theorem checkedPart2Row0165Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0165 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0165 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0165Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0165 : indexedFinalGate seedPart2Row0165 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0165) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0165Mark00, checkedPart2Row0165Mark01, checkedPart2Row0165Mark02, checkedPart2Row0165Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0165

theorem checkedPart2Row0166Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0166 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0166 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0166Mark00]; decide +kernel

theorem checkedPart2Row0166Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0166 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0166 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0166Mark01]; decide +kernel

theorem checkedPart2Row0166Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0166 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0166 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0166Mark02]; decide +kernel

theorem checkedPart2Row0166Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0166 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0166 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0166Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0166 : indexedFinalGate seedPart2Row0166 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0166) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0166Mark00, checkedPart2Row0166Mark01, checkedPart2Row0166Mark02, checkedPart2Row0166Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0166

theorem checkedPart2Row0167Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0167 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0167 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0167Mark00]; decide +kernel

theorem checkedPart2Row0167Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0167 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0167 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0167Mark01]; decide +kernel

theorem checkedPart2Row0167Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0167 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0167 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0167Mark02]; decide +kernel

theorem checkedPart2Row0167Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0167 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0167 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0167Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0167 : indexedFinalGate seedPart2Row0167 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0167) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0167Mark00, checkedPart2Row0167Mark01, checkedPart2Row0167Mark02, checkedPart2Row0167Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0167

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
