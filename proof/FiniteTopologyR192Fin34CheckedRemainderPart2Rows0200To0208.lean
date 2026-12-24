module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0200To0208
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0200Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0200 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0200 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0200Mark00]; decide +kernel

theorem checkedPart2Row0200Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0200 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0200 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0200Mark01]; decide +kernel

theorem checkedPart2Row0200Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0200 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0200 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0200Mark02]; decide +kernel

theorem checkedPart2Row0200Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0200 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0200 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0200Mark03]; decide +kernel

theorem checkedPart2Row0200Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0200 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0200 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0200Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0200 : indexedFinalGate seedPart2Row0200 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0200) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0200Mark00, checkedPart2Row0200Mark01, checkedPart2Row0200Mark02, checkedPart2Row0200Mark03, checkedPart2Row0200Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0200

theorem checkedPart2Row0201Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0201 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0201 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0201Mark00]; decide +kernel

theorem checkedPart2Row0201Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0201 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0201 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0201Mark01]; decide +kernel

theorem checkedPart2Row0201Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0201 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0201 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0201Mark02]; decide +kernel

theorem checkedPart2Row0201Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0201 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0201 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0201Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0201 : indexedFinalGate seedPart2Row0201 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0201) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0201Mark00, checkedPart2Row0201Mark01, checkedPart2Row0201Mark02, checkedPart2Row0201Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0201

theorem checkedPart2Row0202Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0202 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0202 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0202Mark00]; decide +kernel

theorem checkedPart2Row0202Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0202 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0202 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0202Mark01]; decide +kernel

theorem checkedPart2Row0202Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0202 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0202 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0202Mark02]; decide +kernel

theorem checkedPart2Row0202Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0202 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0202 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0202Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0202 : indexedFinalGate seedPart2Row0202 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0202) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0202Mark00, checkedPart2Row0202Mark01, checkedPart2Row0202Mark02, checkedPart2Row0202Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0202

theorem checkedPart2Row0203Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0203 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0203 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0203Mark00]; decide +kernel

theorem checkedPart2Row0203Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0203 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0203 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0203Mark01]; decide +kernel

theorem checkedPart2Row0203Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0203 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0203 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0203Mark02]; decide +kernel

theorem checkedPart2Row0203Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0203 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0203 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0203Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0203 : indexedFinalGate seedPart2Row0203 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0203) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0203Mark00, checkedPart2Row0203Mark01, checkedPart2Row0203Mark02, checkedPart2Row0203Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0203

theorem checkedPart2Row0204Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0204 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0204 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0204Mark00]; decide +kernel

theorem checkedPart2Row0204Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0204 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0204 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0204Mark01]; decide +kernel

theorem checkedPart2Row0204Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0204 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0204 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0204Mark02]; decide +kernel

theorem checkedPart2Row0204Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0204 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0204 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0204Mark03]; decide +kernel

theorem checkedPart2Row0204Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0204 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0204 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0204Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0204 : indexedFinalGate seedPart2Row0204 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0204) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0204Mark00, checkedPart2Row0204Mark01, checkedPart2Row0204Mark02, checkedPart2Row0204Mark03, checkedPart2Row0204Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0204

theorem checkedPart2Row0205Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0205 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0205 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0205Mark00]; decide +kernel

theorem checkedPart2Row0205Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0205 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0205 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0205Mark01]; decide +kernel

theorem checkedPart2Row0205Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0205 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0205 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0205Mark02]; decide +kernel

theorem checkedPart2Row0205Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0205 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0205 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0205Mark03]; decide +kernel

theorem checkedPart2Row0205Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0205 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0205 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0205Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0205 : indexedFinalGate seedPart2Row0205 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0205) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0205Mark00, checkedPart2Row0205Mark01, checkedPart2Row0205Mark02, checkedPart2Row0205Mark03, checkedPart2Row0205Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0205

theorem checkedPart2Row0206Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0206 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0206 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0206Mark00]; decide +kernel

theorem checkedPart2Row0206Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0206 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0206 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0206Mark01]; decide +kernel

theorem checkedPart2Row0206Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0206 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0206 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0206Mark02]; decide +kernel

theorem checkedPart2Row0206Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0206 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0206 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0206Mark03]; decide +kernel

theorem checkedPart2Row0206Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0206 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0206 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0206Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0206 : indexedFinalGate seedPart2Row0206 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0206) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0206Mark00, checkedPart2Row0206Mark01, checkedPart2Row0206Mark02, checkedPart2Row0206Mark03, checkedPart2Row0206Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0206

theorem checkedPart2Row0207Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0207 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0207 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0207Mark00]; decide +kernel

theorem checkedPart2Row0207Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0207 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0207 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0207Mark01]; decide +kernel

theorem checkedPart2Row0207Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0207 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0207 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0207Mark02]; decide +kernel

theorem checkedPart2Row0207Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0207 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0207 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0207Mark03]; decide +kernel

theorem checkedPart2Row0207Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0207 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0207 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0207Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0207 : indexedFinalGate seedPart2Row0207 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0207) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0207Mark00, checkedPart2Row0207Mark01, checkedPart2Row0207Mark02, checkedPart2Row0207Mark03, checkedPart2Row0207Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0207

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
