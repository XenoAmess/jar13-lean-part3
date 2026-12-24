module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0104To0112
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0104Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0104 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0104 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0104Mark00]; decide +kernel

theorem checkedPart2Row0104Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0104 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0104 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0104Mark01]; decide +kernel

theorem checkedPart2Row0104Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0104 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0104 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0104Mark02]; decide +kernel

theorem checkedPart2Row0104Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0104 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0104 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0104Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0104 : indexedFinalGate seedPart2Row0104 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0104) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0104Mark00, checkedPart2Row0104Mark01, checkedPart2Row0104Mark02, checkedPart2Row0104Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0104

theorem checkedPart2Row0105Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0105 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0105 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0105Mark00]; decide +kernel

theorem checkedPart2Row0105Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0105 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0105 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0105Mark01]; decide +kernel

theorem checkedPart2Row0105Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0105 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0105 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0105Mark02]; decide +kernel

theorem checkedPart2Row0105Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0105 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0105 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0105Mark03]; decide +kernel

theorem checkedPart2Row0105Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0105 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0105 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0105Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0105 : indexedFinalGate seedPart2Row0105 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0105) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0105Mark00, checkedPart2Row0105Mark01, checkedPart2Row0105Mark02, checkedPart2Row0105Mark03, checkedPart2Row0105Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0105

theorem checkedPart2Row0106Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0106 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0106 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0106Mark00]; decide +kernel

theorem checkedPart2Row0106Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0106 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0106 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0106Mark01]; decide +kernel

theorem checkedPart2Row0106Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0106 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0106 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0106Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0106 : indexedFinalGate seedPart2Row0106 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0106) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0106Mark00, checkedPart2Row0106Mark01, checkedPart2Row0106Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0106

theorem checkedPart2Row0107Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0107 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0107 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0107Mark00]; decide +kernel

theorem checkedPart2Row0107Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0107 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0107 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0107Mark01]; decide +kernel

theorem checkedPart2Row0107Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0107 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0107 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0107Mark02]; decide +kernel

theorem checkedPart2Row0107Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0107 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0107 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0107Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0107 : indexedFinalGate seedPart2Row0107 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0107) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0107Mark00, checkedPart2Row0107Mark01, checkedPart2Row0107Mark02, checkedPart2Row0107Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0107

theorem checkedPart2Row0108Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0108 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0108 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0108Mark00]; decide +kernel

theorem checkedPart2Row0108Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0108 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0108 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0108Mark01]; decide +kernel

theorem checkedPart2Row0108Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0108 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0108 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0108Mark02]; decide +kernel

theorem checkedPart2Row0108Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0108 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0108 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0108Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0108 : indexedFinalGate seedPart2Row0108 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0108) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0108Mark00, checkedPart2Row0108Mark01, checkedPart2Row0108Mark02, checkedPart2Row0108Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0108

theorem checkedPart2Row0109Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0109 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0109 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0109Mark00]; decide +kernel

theorem checkedPart2Row0109Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0109 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0109 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0109Mark01]; decide +kernel

theorem checkedPart2Row0109Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0109 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0109 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0109Mark02]; decide +kernel

theorem checkedPart2Row0109Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0109 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0109 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0109Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0109 : indexedFinalGate seedPart2Row0109 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0109) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0109Mark00, checkedPart2Row0109Mark01, checkedPart2Row0109Mark02, checkedPart2Row0109Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0109

theorem checkedPart2Row0110Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0110 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0110 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0110Mark00]; decide +kernel

theorem checkedPart2Row0110Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0110 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0110 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0110Mark01]; decide +kernel

theorem checkedPart2Row0110Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0110 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0110 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0110Mark02]; decide +kernel

theorem checkedPart2Row0110Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0110 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0110 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0110Mark03]; decide +kernel

theorem checkedPart2Row0110Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0110 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0110 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0110Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0110 : indexedFinalGate seedPart2Row0110 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0110) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0110Mark00, checkedPart2Row0110Mark01, checkedPart2Row0110Mark02, checkedPart2Row0110Mark03, checkedPart2Row0110Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0110

theorem checkedPart2Row0111Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0111 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0111 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0111Mark00]; decide +kernel

theorem checkedPart2Row0111Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0111 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0111 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0111Mark01]; decide +kernel

theorem checkedPart2Row0111Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0111 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0111 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0111Mark02]; decide +kernel

theorem checkedPart2Row0111Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0111 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0111 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0111Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0111 : indexedFinalGate seedPart2Row0111 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0111) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0111Mark00, checkedPart2Row0111Mark01, checkedPart2Row0111Mark02, checkedPart2Row0111Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0111

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
