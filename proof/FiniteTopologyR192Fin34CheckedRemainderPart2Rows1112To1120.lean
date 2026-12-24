module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1112To1120
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1112Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1112 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1112 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1112Mark00]; decide +kernel

theorem checkedPart2Row1112Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1112 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1112 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1112Mark01]; decide +kernel

theorem checkedPart2Row1112Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1112 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1112 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1112Mark02]; decide +kernel

theorem checkedPart2Row1112Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1112 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1112 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1112Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1112 : indexedFinalGate seedPart2Row1112 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1112) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1112Mark00, checkedPart2Row1112Mark01, checkedPart2Row1112Mark02, checkedPart2Row1112Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1112

theorem checkedPart2Row1113Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1113 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1113 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1113Mark00]; decide +kernel

theorem checkedPart2Row1113Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1113 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1113 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1113Mark01]; decide +kernel

theorem checkedPart2Row1113Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1113 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1113 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1113Mark02]; decide +kernel

theorem checkedPart2Row1113Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1113 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1113 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1113Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1113 : indexedFinalGate seedPart2Row1113 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1113) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1113Mark00, checkedPart2Row1113Mark01, checkedPart2Row1113Mark02, checkedPart2Row1113Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1113

theorem checkedPart2Row1114Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1114 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1114 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1114Mark00]; decide +kernel

theorem checkedPart2Row1114Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1114 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1114 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1114Mark01]; decide +kernel

theorem checkedPart2Row1114Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1114 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1114 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1114Mark02]; decide +kernel

theorem checkedPart2Row1114Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1114 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1114 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1114Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1114 : indexedFinalGate seedPart2Row1114 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1114) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1114Mark00, checkedPart2Row1114Mark01, checkedPart2Row1114Mark02, checkedPart2Row1114Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1114

theorem checkedPart2Row1115Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1115 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1115 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1115Mark00]; decide +kernel

theorem checkedPart2Row1115Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1115 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1115 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1115Mark01]; decide +kernel

theorem checkedPart2Row1115Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1115 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1115 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1115Mark02]; decide +kernel

theorem checkedPart2Row1115Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1115 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1115 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1115Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1115 : indexedFinalGate seedPart2Row1115 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1115) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1115Mark00, checkedPart2Row1115Mark01, checkedPart2Row1115Mark02, checkedPart2Row1115Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1115

theorem checkedPart2Row1116Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1116 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1116 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1116Mark00]; decide +kernel

theorem checkedPart2Row1116Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1116 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1116 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1116Mark01]; decide +kernel

theorem checkedPart2Row1116Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1116 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1116 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1116Mark02]; decide +kernel

theorem checkedPart2Row1116Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1116 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1116 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1116Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1116 : indexedFinalGate seedPart2Row1116 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1116) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1116Mark00, checkedPart2Row1116Mark01, checkedPart2Row1116Mark02, checkedPart2Row1116Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1116

theorem checkedPart2Row1117Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1117 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1117 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1117Mark00]; decide +kernel

theorem checkedPart2Row1117Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1117 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1117 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1117Mark01]; decide +kernel

theorem checkedPart2Row1117Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1117 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1117 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1117Mark02]; decide +kernel

theorem checkedPart2Row1117Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1117 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1117 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1117Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_1117 : indexedFinalGate seedPart2Row1117 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1117) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1117Mark00, checkedPart2Row1117Mark01, checkedPart2Row1117Mark02, checkedPart2Row1117Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1117

theorem checkedPart2Row1118Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1118 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1118 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1118Mark00]; decide +kernel

theorem checkedPart2Row1118Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1118 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1118 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1118Mark01]; decide +kernel

theorem checkedPart2Row1118Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1118 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1118 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1118Mark02]; decide +kernel

theorem checkedPart2Row1118Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1118 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1118 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1118Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1118 : indexedFinalGate seedPart2Row1118 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1118) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1118Mark00, checkedPart2Row1118Mark01, checkedPart2Row1118Mark02, checkedPart2Row1118Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1118

theorem checkedPart2Row1119Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1119 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1119 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1119Mark00]; decide +kernel

theorem checkedPart2Row1119Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1119 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1119 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1119Mark01]; decide +kernel

theorem checkedPart2Row1119Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1119 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1119 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1119Mark02]; decide +kernel

theorem checkedPart2Row1119Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1119 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1119 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1119Mark03]; decide +kernel

theorem checkedPart2Row1119Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1119 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1119 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1119Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1119 : indexedFinalGate seedPart2Row1119 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1119) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1119Mark00, checkedPart2Row1119Mark01, checkedPart2Row1119Mark02, checkedPart2Row1119Mark03, checkedPart2Row1119Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1119

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
