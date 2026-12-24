module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0832To0840
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0832Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0832 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0832 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0832Mark00]; decide +kernel

theorem checkedPart2Row0832Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0832 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0832 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0832Mark01]; decide +kernel

theorem checkedPart2Row0832Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0832 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0832 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0832Mark02]; decide +kernel

theorem checkedPart2Row0832Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0832 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0832 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0832Mark03]; decide +kernel

theorem checkedPart2Row0832Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0832 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0832 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0832Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0832 : indexedFinalGate seedPart2Row0832 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0832) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0832Mark00, checkedPart2Row0832Mark01, checkedPart2Row0832Mark02, checkedPart2Row0832Mark03, checkedPart2Row0832Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0832

theorem checkedPart2Row0833Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0833 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0833 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0833Mark00]; decide +kernel

theorem checkedPart2Row0833Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0833 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0833 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0833Mark01]; decide +kernel

theorem checkedPart2Row0833Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0833 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0833 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0833Mark02]; decide +kernel

theorem checkedPart2Row0833Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0833 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0833 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0833Mark03]; decide +kernel

theorem checkedPart2Row0833Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0833 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0833 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0833Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0833 : indexedFinalGate seedPart2Row0833 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0833) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0833Mark00, checkedPart2Row0833Mark01, checkedPart2Row0833Mark02, checkedPart2Row0833Mark03, checkedPart2Row0833Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0833

theorem checkedPart2Row0834Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0834 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0834 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0834Mark00]; decide +kernel

theorem checkedPart2Row0834Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0834 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0834 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0834Mark01]; decide +kernel

theorem checkedPart2Row0834Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0834 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0834 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0834Mark02]; decide +kernel

theorem checkedPart2Row0834Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0834 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0834 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0834Mark03]; decide +kernel

theorem checkedPart2Row0834Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0834 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0834 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0834Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0834 : indexedFinalGate seedPart2Row0834 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0834) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0834Mark00, checkedPart2Row0834Mark01, checkedPart2Row0834Mark02, checkedPart2Row0834Mark03, checkedPart2Row0834Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0834

theorem checkedPart2Row0835Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0835 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0835 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0835Mark00]; decide +kernel

theorem checkedPart2Row0835Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0835 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0835 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0835Mark01]; decide +kernel

theorem checkedPart2Row0835Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0835 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0835 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0835Mark02]; decide +kernel

theorem checkedPart2Row0835Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0835 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0835 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0835Mark03]; decide +kernel

theorem checkedPart2Row0835Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0835 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0835 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0835Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0835 : indexedFinalGate seedPart2Row0835 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0835) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0835Mark00, checkedPart2Row0835Mark01, checkedPart2Row0835Mark02, checkedPart2Row0835Mark03, checkedPart2Row0835Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0835

theorem checkedPart2Row0836Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0836 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0836 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0836Mark01]; decide +kernel

theorem checkedPart2Row0836Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0836 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0836 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0836Mark02]; decide +kernel

theorem checkedPart2Row0836Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0836 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0836 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0836Mark03]; decide +kernel

theorem checkedPart2Row0836Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0836 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0836 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0836Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0836 : indexedFinalGate seedPart2Row0836 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0836) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0836Mark01, checkedPart2Row0836Mark02, checkedPart2Row0836Mark03, checkedPart2Row0836Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0836

theorem checkedPart2Row0837Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0837 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0837 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0837Mark00]; decide +kernel

theorem checkedPart2Row0837Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0837 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0837 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0837Mark01]; decide +kernel

theorem checkedPart2Row0837Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0837 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0837 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0837Mark02]; decide +kernel

theorem checkedPart2Row0837Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0837 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0837 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0837Mark03]; decide +kernel

theorem checkedPart2Row0837Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0837 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0837 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0837Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0837 : indexedFinalGate seedPart2Row0837 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0837) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0837Mark00, checkedPart2Row0837Mark01, checkedPart2Row0837Mark02, checkedPart2Row0837Mark03, checkedPart2Row0837Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0837

theorem checkedPart2Row0838Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0838 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0838 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0838Mark00]; decide +kernel

theorem checkedPart2Row0838Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0838 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0838 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0838Mark01]; decide +kernel

theorem checkedPart2Row0838Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0838 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0838 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0838Mark02]; decide +kernel

theorem checkedPart2Row0838Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0838 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0838 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0838Mark03]; decide +kernel

theorem checkedPart2Row0838Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0838 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0838 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0838Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0838 : indexedFinalGate seedPart2Row0838 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0838) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0838Mark00, checkedPart2Row0838Mark01, checkedPart2Row0838Mark02, checkedPart2Row0838Mark03, checkedPart2Row0838Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0838

theorem checkedPart2Row0839Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0839 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0839 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0839Mark00]; decide +kernel

theorem checkedPart2Row0839Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0839 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0839 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0839Mark01]; decide +kernel

theorem checkedPart2Row0839Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0839 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0839 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0839Mark02]; decide +kernel

theorem checkedPart2Row0839Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0839 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0839 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0839Mark03]; decide +kernel

theorem checkedPart2Row0839Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0839 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0839 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0839Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0839 : indexedFinalGate seedPart2Row0839 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0839) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0839Mark00, checkedPart2Row0839Mark01, checkedPart2Row0839Mark02, checkedPart2Row0839Mark03, checkedPart2Row0839Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0839

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
