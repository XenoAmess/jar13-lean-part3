module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0616To0624
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0616Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0616 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0616 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0616Mark00]; decide +kernel

theorem checkedPart2Row0616Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0616 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0616 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0616Mark01]; decide +kernel

theorem checkedPart2Row0616Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0616 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0616 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0616Mark02]; decide +kernel

theorem checkedPart2Row0616Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0616 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0616 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0616Mark03]; decide +kernel

theorem checkedPart2Row0616Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0616 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0616 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0616Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0616 : indexedFinalGate seedPart2Row0616 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0616) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0616Mark00, checkedPart2Row0616Mark01, checkedPart2Row0616Mark02, checkedPart2Row0616Mark03, checkedPart2Row0616Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0616

theorem checkedPart2Row0617Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0617 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0617 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0617Mark00]; decide +kernel

theorem checkedPart2Row0617Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0617 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0617 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0617Mark01]; decide +kernel

theorem checkedPart2Row0617Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0617 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0617 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0617Mark02]; decide +kernel

theorem checkedPart2Row0617Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0617 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0617 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0617Mark03]; decide +kernel

theorem checkedPart2Row0617Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0617 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0617 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0617Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0617 : indexedFinalGate seedPart2Row0617 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0617) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0617Mark00, checkedPart2Row0617Mark01, checkedPart2Row0617Mark02, checkedPart2Row0617Mark03, checkedPart2Row0617Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0617

theorem checkedPart2Row0618Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0618 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0618 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0618Mark00]; decide +kernel

theorem checkedPart2Row0618Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0618 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0618 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0618Mark01]; decide +kernel

theorem checkedPart2Row0618Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0618 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0618 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0618Mark02]; decide +kernel

theorem checkedPart2Row0618Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0618 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0618 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0618Mark03]; decide +kernel

theorem checkedPart2Row0618Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0618 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0618 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0618Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0618 : indexedFinalGate seedPart2Row0618 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0618) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0618Mark00, checkedPart2Row0618Mark01, checkedPart2Row0618Mark02, checkedPart2Row0618Mark03, checkedPart2Row0618Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0618

theorem checkedPart2Row0619Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0619 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0619 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0619Mark01]; decide +kernel

theorem checkedPart2Row0619Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0619 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0619 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0619Mark02]; decide +kernel

theorem checkedPart2Row0619Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0619 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0619 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0619Mark03]; decide +kernel

theorem checkedPart2Row0619Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0619 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0619 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0619Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0619 : indexedFinalGate seedPart2Row0619 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0619) =
      ([1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0619Mark01, checkedPart2Row0619Mark02, checkedPart2Row0619Mark03, checkedPart2Row0619Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0619

theorem checkedPart2Row0620Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0620 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0620 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0620Mark00]; decide +kernel

theorem checkedPart2Row0620Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0620 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0620 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0620Mark01]; decide +kernel

theorem checkedPart2Row0620Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0620 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0620 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0620Mark02]; decide +kernel

theorem checkedPart2Row0620Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0620 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0620 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0620Mark03]; decide +kernel

theorem checkedPart2Row0620Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0620 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0620 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0620Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0620 : indexedFinalGate seedPart2Row0620 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0620) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0620Mark00, checkedPart2Row0620Mark01, checkedPart2Row0620Mark02, checkedPart2Row0620Mark03, checkedPart2Row0620Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0620

theorem checkedPart2Row0621Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0621 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0621 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0621Mark00]; decide +kernel

theorem checkedPart2Row0621Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0621 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0621 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0621Mark01]; decide +kernel

theorem checkedPart2Row0621Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0621 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0621 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0621Mark02]; decide +kernel

theorem checkedPart2Row0621Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0621 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0621 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0621Mark03]; decide +kernel

theorem checkedPart2Row0621Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0621 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0621 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0621Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0621 : indexedFinalGate seedPart2Row0621 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0621) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0621Mark00, checkedPart2Row0621Mark01, checkedPart2Row0621Mark02, checkedPart2Row0621Mark03, checkedPart2Row0621Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0621

theorem checkedPart2Row0622Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0622 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0622 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0622Mark00]; decide +kernel

theorem checkedPart2Row0622Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0622 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0622 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0622Mark01]; decide +kernel

theorem checkedPart2Row0622Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0622 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0622 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0622Mark02]; decide +kernel

theorem checkedPart2Row0622Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0622 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0622 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0622Mark03]; decide +kernel

theorem checkedPart2Row0622Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0622 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0622 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0622Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0622 : indexedFinalGate seedPart2Row0622 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0622) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0622Mark00, checkedPart2Row0622Mark01, checkedPart2Row0622Mark02, checkedPart2Row0622Mark03, checkedPart2Row0622Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0622

theorem checkedPart2Row0623Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0623 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0623 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0623Mark00]; decide +kernel

theorem checkedPart2Row0623Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0623 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0623 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0623Mark01]; decide +kernel

theorem checkedPart2Row0623Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0623 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0623 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0623Mark02]; decide +kernel

theorem checkedPart2Row0623Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0623 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0623 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0623Mark03]; decide +kernel

theorem checkedPart2Row0623Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0623 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0623 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0623Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0623 : indexedFinalGate seedPart2Row0623 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0623) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0623Mark00, checkedPart2Row0623Mark01, checkedPart2Row0623Mark02, checkedPart2Row0623Mark03, checkedPart2Row0623Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0623

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
