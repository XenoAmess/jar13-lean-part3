module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0112To0120
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0112Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0112 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0112 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0112Mark00]; decide +kernel

theorem checkedPart2Row0112Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0112 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0112 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0112Mark01]; decide +kernel

theorem checkedPart2Row0112Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0112 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0112 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0112Mark02]; decide +kernel

theorem checkedPart2Row0112Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0112 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0112 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0112Mark03]; decide +kernel

theorem checkedPart2Row0112Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0112 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0112 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0112Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0112 : indexedFinalGate seedPart2Row0112 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0112) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0112Mark00, checkedPart2Row0112Mark01, checkedPart2Row0112Mark02, checkedPart2Row0112Mark03, checkedPart2Row0112Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0112

theorem checkedPart2Row0113Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0113 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0113 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0113Mark00]; decide +kernel

theorem checkedPart2Row0113Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0113 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0113 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0113Mark01]; decide +kernel

theorem checkedPart2Row0113Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0113 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0113 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0113Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0113 : indexedFinalGate seedPart2Row0113 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0113) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0113Mark00, checkedPart2Row0113Mark01, checkedPart2Row0113Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0113

theorem checkedPart2Row0114Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0114 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0114 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0114Mark00]; decide +kernel

theorem checkedPart2Row0114Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0114 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0114 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0114Mark01]; decide +kernel

theorem checkedPart2Row0114Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0114 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0114 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0114Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0114 : indexedFinalGate seedPart2Row0114 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0114) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0114Mark00, checkedPart2Row0114Mark01, checkedPart2Row0114Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0114

theorem checkedPart2Row0115Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0115 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0115 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0115Mark00]; decide +kernel

theorem checkedPart2Row0115Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0115 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0115 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0115Mark01]; decide +kernel

theorem checkedPart2Row0115Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0115 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0115 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0115Mark02]; decide +kernel

theorem checkedPart2Row0115Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0115 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0115 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0115Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0115 : indexedFinalGate seedPart2Row0115 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0115) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0115Mark00, checkedPart2Row0115Mark01, checkedPart2Row0115Mark02, checkedPart2Row0115Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0115

theorem checkedPart2Row0116Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0116 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0116 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0116Mark00]; decide +kernel

theorem checkedPart2Row0116Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0116 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0116 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0116Mark01]; decide +kernel

theorem checkedPart2Row0116Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0116 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0116 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0116Mark02]; decide +kernel

theorem checkedPart2Row0116Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0116 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0116 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0116Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0116 : indexedFinalGate seedPart2Row0116 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0116) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0116Mark00, checkedPart2Row0116Mark01, checkedPart2Row0116Mark02, checkedPart2Row0116Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0116

theorem checkedPart2Row0117Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0117 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0117 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0117Mark00]; decide +kernel

theorem checkedPart2Row0117Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0117 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0117 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0117Mark01]; decide +kernel

theorem checkedPart2Row0117Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0117 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0117 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0117Mark02]; decide +kernel

theorem checkedPart2Row0117Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0117 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0117 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0117Mark03]; decide +kernel

theorem checkedPart2Row0117Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0117 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0117 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0117Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0117 : indexedFinalGate seedPart2Row0117 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0117) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0117Mark00, checkedPart2Row0117Mark01, checkedPart2Row0117Mark02, checkedPart2Row0117Mark03, checkedPart2Row0117Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0117

theorem checkedPart2Row0118Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0118 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0118 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0118Mark00]; decide +kernel

theorem checkedPart2Row0118Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0118 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0118 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0118Mark01]; decide +kernel

theorem checkedPart2Row0118Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0118 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0118 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0118Mark02]; decide +kernel

theorem indexed_final_gate_part2_row_0118 : indexedFinalGate seedPart2Row0118 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0118) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0118Mark00, checkedPart2Row0118Mark01, checkedPart2Row0118Mark02, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0118

theorem checkedPart2Row0119Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0119 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0119 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0119Mark00]; decide +kernel

theorem checkedPart2Row0119Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0119 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0119 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0119Mark01]; decide +kernel

theorem checkedPart2Row0119Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0119 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0119 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0119Mark02]; decide +kernel

theorem checkedPart2Row0119Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0119 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0119 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0119Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0119 : indexedFinalGate seedPart2Row0119 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0119) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0119Mark00, checkedPart2Row0119Mark01, checkedPart2Row0119Mark02, checkedPart2Row0119Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0119

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
