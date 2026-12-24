module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0776To0784
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0776Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0776 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0776 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0776Mark00]; decide +kernel

theorem checkedPart2Row0776Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0776 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0776 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0776Mark01]; decide +kernel

theorem checkedPart2Row0776Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0776 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0776 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0776Mark02]; decide +kernel

theorem checkedPart2Row0776Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0776 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0776 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0776Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0776 : indexedFinalGate seedPart2Row0776 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0776) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0776Mark00, checkedPart2Row0776Mark01, checkedPart2Row0776Mark02, checkedPart2Row0776Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0776

theorem checkedPart2Row0777Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0777 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0777 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0777Mark00]; decide +kernel

theorem checkedPart2Row0777Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0777 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0777 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0777Mark01]; decide +kernel

theorem checkedPart2Row0777Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0777 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0777 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0777Mark02]; decide +kernel

theorem checkedPart2Row0777Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0777 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0777 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0777Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0777 : indexedFinalGate seedPart2Row0777 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0777) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0777Mark00, checkedPart2Row0777Mark01, checkedPart2Row0777Mark02, checkedPart2Row0777Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0777

theorem checkedPart2Row0778Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0778 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0778 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0778Mark00]; decide +kernel

theorem checkedPart2Row0778Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0778 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0778 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0778Mark01]; decide +kernel

theorem checkedPart2Row0778Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0778 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0778 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0778Mark02]; decide +kernel

theorem checkedPart2Row0778Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0778 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0778 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0778Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0778 : indexedFinalGate seedPart2Row0778 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0778) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0778Mark00, checkedPart2Row0778Mark01, checkedPart2Row0778Mark02, checkedPart2Row0778Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0778

theorem checkedPart2Row0779Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0779 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0779 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0779Mark00]; decide +kernel

theorem checkedPart2Row0779Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0779 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0779 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0779Mark01]; decide +kernel

theorem checkedPart2Row0779Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0779 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0779 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0779Mark02]; decide +kernel

theorem checkedPart2Row0779Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0779 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0779 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0779Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0779 : indexedFinalGate seedPart2Row0779 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0779) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0779Mark00, checkedPart2Row0779Mark01, checkedPart2Row0779Mark02, checkedPart2Row0779Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0779

theorem checkedPart2Row0780Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0780 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0780 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0780Mark00]; decide +kernel

theorem checkedPart2Row0780Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0780 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0780 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0780Mark01]; decide +kernel

theorem checkedPart2Row0780Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0780 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0780 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0780Mark02]; decide +kernel

theorem checkedPart2Row0780Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0780 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0780 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0780Mark03]; decide +kernel

theorem checkedPart2Row0780Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0780 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0780 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0780Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0780 : indexedFinalGate seedPart2Row0780 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0780) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0780Mark00, checkedPart2Row0780Mark01, checkedPart2Row0780Mark02, checkedPart2Row0780Mark03, checkedPart2Row0780Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0780

theorem checkedPart2Row0781Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0781 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0781 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0781Mark00]; decide +kernel

theorem checkedPart2Row0781Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0781 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0781 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0781Mark01]; decide +kernel

theorem checkedPart2Row0781Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0781 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0781 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0781Mark02]; decide +kernel

theorem checkedPart2Row0781Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0781 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0781 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0781Mark03]; decide +kernel

theorem checkedPart2Row0781Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0781 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0781 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0781Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0781 : indexedFinalGate seedPart2Row0781 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0781) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0781Mark00, checkedPart2Row0781Mark01, checkedPart2Row0781Mark02, checkedPart2Row0781Mark03, checkedPart2Row0781Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0781

theorem checkedPart2Row0782Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0782 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0782 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0782Mark00]; decide +kernel

theorem checkedPart2Row0782Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0782 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0782 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0782Mark01]; decide +kernel

theorem checkedPart2Row0782Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0782 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0782 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0782Mark02]; decide +kernel

theorem checkedPart2Row0782Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0782 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0782 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0782Mark03]; decide +kernel

theorem checkedPart2Row0782Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0782 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0782 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0782Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0782 : indexedFinalGate seedPart2Row0782 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0782) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0782Mark00, checkedPart2Row0782Mark01, checkedPart2Row0782Mark02, checkedPart2Row0782Mark03, checkedPart2Row0782Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0782

theorem checkedPart2Row0783Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0783 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0783 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0783Mark00]; decide +kernel

theorem checkedPart2Row0783Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0783 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0783 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0783Mark01]; decide +kernel

theorem checkedPart2Row0783Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0783 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0783 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0783Mark02]; decide +kernel

theorem checkedPart2Row0783Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0783 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0783 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0783Mark03]; decide +kernel

theorem checkedPart2Row0783Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0783 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0783 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0783Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0783 : indexedFinalGate seedPart2Row0783 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0783) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0783Mark00, checkedPart2Row0783Mark01, checkedPart2Row0783Mark02, checkedPart2Row0783Mark03, checkedPart2Row0783Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0783

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
