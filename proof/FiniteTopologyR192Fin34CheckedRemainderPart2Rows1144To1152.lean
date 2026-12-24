module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1144To1152
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1144Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1144 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1144 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1144Mark01]; decide +kernel

theorem checkedPart2Row1144Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1144 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1144 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1144Mark02]; decide +kernel

theorem checkedPart2Row1144Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1144 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1144 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1144Mark03]; decide +kernel

theorem checkedPart2Row1144Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1144 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1144 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1144Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1144 : indexedFinalGate seedPart2Row1144 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1144) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1144Mark01, checkedPart2Row1144Mark02, checkedPart2Row1144Mark03, checkedPart2Row1144Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1144

theorem checkedPart2Row1145Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1145 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1145 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1145Mark00]; decide +kernel

theorem checkedPart2Row1145Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1145 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1145 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1145Mark01]; decide +kernel

theorem checkedPart2Row1145Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1145 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1145 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1145Mark02]; decide +kernel

theorem checkedPart2Row1145Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1145 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1145 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1145Mark03]; decide +kernel

theorem checkedPart2Row1145Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1145 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1145 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1145Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1145 : indexedFinalGate seedPart2Row1145 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1145) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1145Mark00, checkedPart2Row1145Mark01, checkedPart2Row1145Mark02, checkedPart2Row1145Mark03, checkedPart2Row1145Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1145

theorem checkedPart2Row1146Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1146 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1146 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1146Mark00]; decide +kernel

theorem checkedPart2Row1146Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1146 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1146 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1146Mark01]; decide +kernel

theorem checkedPart2Row1146Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1146 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1146 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1146Mark02]; decide +kernel

theorem checkedPart2Row1146Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1146 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1146 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1146Mark03]; decide +kernel

theorem checkedPart2Row1146Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1146 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1146 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1146Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1146 : indexedFinalGate seedPart2Row1146 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1146) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1146Mark00, checkedPart2Row1146Mark01, checkedPart2Row1146Mark02, checkedPart2Row1146Mark03, checkedPart2Row1146Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1146

theorem checkedPart2Row1147Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1147 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1147 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1147Mark00]; decide +kernel

theorem checkedPart2Row1147Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1147 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1147 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1147Mark01]; decide +kernel

theorem checkedPart2Row1147Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1147 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1147 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1147Mark02]; decide +kernel

theorem checkedPart2Row1147Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1147 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1147 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1147Mark03]; decide +kernel

theorem checkedPart2Row1147Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1147 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1147 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1147Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1147 : indexedFinalGate seedPart2Row1147 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1147) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1147Mark00, checkedPart2Row1147Mark01, checkedPart2Row1147Mark02, checkedPart2Row1147Mark03, checkedPart2Row1147Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1147

theorem checkedPart2Row1148Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1148 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1148 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1148Mark01]; decide +kernel

theorem checkedPart2Row1148Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1148 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1148 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1148Mark02]; decide +kernel

theorem checkedPart2Row1148Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1148 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1148 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1148Mark03]; decide +kernel

theorem checkedPart2Row1148Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1148 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1148 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1148Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1148 : indexedFinalGate seedPart2Row1148 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1148) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1148Mark01, checkedPart2Row1148Mark02, checkedPart2Row1148Mark03, checkedPart2Row1148Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1148

theorem checkedPart2Row1149Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1149 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1149 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1149Mark00]; decide +kernel

theorem checkedPart2Row1149Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1149 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1149 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1149Mark01]; decide +kernel

theorem checkedPart2Row1149Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1149 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1149 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1149Mark02]; decide +kernel

theorem checkedPart2Row1149Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1149 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1149 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1149Mark03]; decide +kernel

theorem checkedPart2Row1149Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1149 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1149 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1149Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1149 : indexedFinalGate seedPart2Row1149 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1149) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1149Mark00, checkedPart2Row1149Mark01, checkedPart2Row1149Mark02, checkedPart2Row1149Mark03, checkedPart2Row1149Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1149

theorem checkedPart2Row1150Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1150 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1150 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1150Mark00]; decide +kernel

theorem checkedPart2Row1150Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1150 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1150 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1150Mark01]; decide +kernel

theorem checkedPart2Row1150Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1150 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1150 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1150Mark02]; decide +kernel

theorem checkedPart2Row1150Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1150 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1150 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1150Mark03]; decide +kernel

theorem checkedPart2Row1150Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1150 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1150 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1150Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1150 : indexedFinalGate seedPart2Row1150 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1150) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1150Mark00, checkedPart2Row1150Mark01, checkedPart2Row1150Mark02, checkedPart2Row1150Mark03, checkedPart2Row1150Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1150

theorem checkedPart2Row1151Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1151 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1151 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1151Mark00]; decide +kernel

theorem checkedPart2Row1151Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1151 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1151 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1151Mark01]; decide +kernel

theorem checkedPart2Row1151Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1151 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1151 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1151Mark02]; decide +kernel

theorem checkedPart2Row1151Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1151 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1151 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1151Mark03]; decide +kernel

theorem checkedPart2Row1151Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1151 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1151 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1151Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1151 : indexedFinalGate seedPart2Row1151 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1151) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1151Mark00, checkedPart2Row1151Mark01, checkedPart2Row1151Mark02, checkedPart2Row1151Mark03, checkedPart2Row1151Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1151

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
