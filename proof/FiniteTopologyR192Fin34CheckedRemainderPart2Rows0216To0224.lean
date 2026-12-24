module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0216To0224
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0216Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0216 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0216 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0216Mark00]; decide +kernel

theorem checkedPart2Row0216Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0216 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0216 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0216Mark01]; decide +kernel

theorem checkedPart2Row0216Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0216 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0216 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0216Mark02]; decide +kernel

theorem checkedPart2Row0216Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0216 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0216 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0216Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0216 : indexedFinalGate seedPart2Row0216 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0216) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0216Mark00, checkedPart2Row0216Mark01, checkedPart2Row0216Mark02, checkedPart2Row0216Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0216

theorem checkedPart2Row0217Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0217 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0217 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0217Mark00]; decide +kernel

theorem checkedPart2Row0217Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0217 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0217 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0217Mark01]; decide +kernel

theorem checkedPart2Row0217Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0217 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0217 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0217Mark02]; decide +kernel

theorem checkedPart2Row0217Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0217 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0217 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0217Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0217 : indexedFinalGate seedPart2Row0217 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0217) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0217Mark00, checkedPart2Row0217Mark01, checkedPart2Row0217Mark02, checkedPart2Row0217Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0217

theorem checkedPart2Row0218Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0218 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0218 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0218Mark00]; decide +kernel

theorem checkedPart2Row0218Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0218 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0218 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0218Mark01]; decide +kernel

theorem checkedPart2Row0218Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0218 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0218 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0218Mark02]; decide +kernel

theorem checkedPart2Row0218Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0218 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0218 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0218Mark03]; decide +kernel

theorem checkedPart2Row0218Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0218 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0218 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0218Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0218 : indexedFinalGate seedPart2Row0218 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0218) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0218Mark00, checkedPart2Row0218Mark01, checkedPart2Row0218Mark02, checkedPart2Row0218Mark03, checkedPart2Row0218Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0218

theorem checkedPart2Row0219Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0219 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0219 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0219Mark00]; decide +kernel

theorem checkedPart2Row0219Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0219 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0219 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0219Mark01]; decide +kernel

theorem checkedPart2Row0219Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0219 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0219 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0219Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0219 : indexedFinalGate seedPart2Row0219 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0219) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0219Mark00, checkedPart2Row0219Mark01, checkedPart2Row0219Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0219

theorem checkedPart2Row0220Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0220 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0220 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0220Mark00]; decide +kernel

theorem checkedPart2Row0220Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0220 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0220 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0220Mark01]; decide +kernel

theorem checkedPart2Row0220Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0220 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0220 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0220Mark02]; decide +kernel

theorem checkedPart2Row0220Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0220 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0220 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0220Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0220 : indexedFinalGate seedPart2Row0220 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0220) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0220Mark00, checkedPart2Row0220Mark01, checkedPart2Row0220Mark02, checkedPart2Row0220Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0220

theorem checkedPart2Row0221Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0221 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0221 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0221Mark00]; decide +kernel

theorem checkedPart2Row0221Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0221 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0221 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0221Mark01]; decide +kernel

theorem checkedPart2Row0221Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0221 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0221 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0221Mark02]; decide +kernel

theorem checkedPart2Row0221Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0221 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0221 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0221Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0221 : indexedFinalGate seedPart2Row0221 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0221) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0221Mark00, checkedPart2Row0221Mark01, checkedPart2Row0221Mark02, checkedPart2Row0221Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0221

theorem checkedPart2Row0222Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0222 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0222 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0222Mark00]; decide +kernel

theorem checkedPart2Row0222Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0222 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0222 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0222Mark01]; decide +kernel

theorem checkedPart2Row0222Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0222 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0222 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0222Mark02]; decide +kernel

theorem checkedPart2Row0222Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0222 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0222 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0222Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0222 : indexedFinalGate seedPart2Row0222 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0222) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0222Mark00, checkedPart2Row0222Mark01, checkedPart2Row0222Mark02, checkedPart2Row0222Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0222

theorem checkedPart2Row0223Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0223 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0223 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0223Mark00]; decide +kernel

theorem checkedPart2Row0223Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0223 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0223 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0223Mark01]; decide +kernel

theorem checkedPart2Row0223Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0223 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0223 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0223Mark02]; decide +kernel

theorem checkedPart2Row0223Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0223 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0223 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0223Mark03]; decide +kernel

theorem checkedPart2Row0223Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0223 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0223 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0223Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0223 : indexedFinalGate seedPart2Row0223 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0223) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0223Mark00, checkedPart2Row0223Mark01, checkedPart2Row0223Mark02, checkedPart2Row0223Mark03, checkedPart2Row0223Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0223

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
