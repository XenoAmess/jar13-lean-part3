module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0752To0760
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0752Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0752 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0752 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0752Mark00]; decide +kernel

theorem checkedPart2Row0752Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0752 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0752 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0752Mark01]; decide +kernel

theorem checkedPart2Row0752Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0752 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0752 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0752Mark02]; decide +kernel

theorem checkedPart2Row0752Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0752 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0752 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0752Mark03]; decide +kernel

theorem checkedPart2Row0752Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0752 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0752 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0752Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0752 : indexedFinalGate seedPart2Row0752 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0752) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0752Mark00, checkedPart2Row0752Mark01, checkedPart2Row0752Mark02, checkedPart2Row0752Mark03, checkedPart2Row0752Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0752

theorem checkedPart2Row0753Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0753 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0753 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0753Mark00]; decide +kernel

theorem checkedPart2Row0753Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0753 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0753 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0753Mark01]; decide +kernel

theorem checkedPart2Row0753Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0753 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0753 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0753Mark02]; decide +kernel

theorem checkedPart2Row0753Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0753 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0753 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0753Mark03]; decide +kernel

theorem checkedPart2Row0753Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0753 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0753 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0753Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0753 : indexedFinalGate seedPart2Row0753 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0753) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0753Mark00, checkedPart2Row0753Mark01, checkedPart2Row0753Mark02, checkedPart2Row0753Mark03, checkedPart2Row0753Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0753

theorem checkedPart2Row0754Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0754 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0754 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0754Mark01]; decide +kernel

theorem checkedPart2Row0754Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0754 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0754 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0754Mark02]; decide +kernel

theorem checkedPart2Row0754Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0754 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0754 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0754Mark03]; decide +kernel

theorem checkedPart2Row0754Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0754 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0754 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0754Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0754 : indexedFinalGate seedPart2Row0754 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0754) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0754Mark01, checkedPart2Row0754Mark02, checkedPart2Row0754Mark03, checkedPart2Row0754Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0754

theorem checkedPart2Row0755Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0755 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0755 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0755Mark00]; decide +kernel

theorem checkedPart2Row0755Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0755 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0755 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0755Mark01]; decide +kernel

theorem checkedPart2Row0755Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0755 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0755 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0755Mark02]; decide +kernel

theorem checkedPart2Row0755Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0755 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0755 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0755Mark03]; decide +kernel

theorem checkedPart2Row0755Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0755 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0755 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0755Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0755 : indexedFinalGate seedPart2Row0755 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0755) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0755Mark00, checkedPart2Row0755Mark01, checkedPart2Row0755Mark02, checkedPart2Row0755Mark03, checkedPart2Row0755Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0755

theorem checkedPart2Row0756Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0756 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0756 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0756Mark00]; decide +kernel

theorem checkedPart2Row0756Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0756 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0756 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0756Mark01]; decide +kernel

theorem checkedPart2Row0756Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0756 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0756 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0756Mark02]; decide +kernel

theorem checkedPart2Row0756Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0756 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0756 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0756Mark03]; decide +kernel

theorem checkedPart2Row0756Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0756 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0756 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0756Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0756 : indexedFinalGate seedPart2Row0756 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0756) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0756Mark00, checkedPart2Row0756Mark01, checkedPart2Row0756Mark02, checkedPart2Row0756Mark03, checkedPart2Row0756Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0756

theorem checkedPart2Row0757Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0757 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0757 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0757Mark00]; decide +kernel

theorem checkedPart2Row0757Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0757 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0757 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0757Mark01]; decide +kernel

theorem checkedPart2Row0757Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0757 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0757 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0757Mark02]; decide +kernel

theorem checkedPart2Row0757Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0757 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0757 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0757Mark03]; decide +kernel

theorem checkedPart2Row0757Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0757 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0757 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0757Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0757 : indexedFinalGate seedPart2Row0757 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0757) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0757Mark00, checkedPart2Row0757Mark01, checkedPart2Row0757Mark02, checkedPart2Row0757Mark03, checkedPart2Row0757Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0757

theorem checkedPart2Row0758Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0758 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0758 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0758Mark00]; decide +kernel

theorem checkedPart2Row0758Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0758 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0758 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0758Mark01]; decide +kernel

theorem checkedPart2Row0758Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0758 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0758 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0758Mark02]; decide +kernel

theorem checkedPart2Row0758Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0758 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0758 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0758Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0758 : indexedFinalGate seedPart2Row0758 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0758) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0758Mark00, checkedPart2Row0758Mark01, checkedPart2Row0758Mark02, checkedPart2Row0758Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0758

theorem checkedPart2Row0759Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0759 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0759 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0759Mark00]; decide +kernel

theorem checkedPart2Row0759Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0759 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0759 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0759Mark01]; decide +kernel

theorem checkedPart2Row0759Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0759 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0759 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0759Mark02]; decide +kernel

theorem checkedPart2Row0759Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0759 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0759 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0759Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0759 : indexedFinalGate seedPart2Row0759 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0759) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0759Mark00, checkedPart2Row0759Mark01, checkedPart2Row0759Mark02, checkedPart2Row0759Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0759

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
