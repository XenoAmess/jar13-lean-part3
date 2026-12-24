module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0552To0560
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0552Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0552 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0552 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0552Mark00]; decide +kernel

theorem checkedPart1Row0552Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0552 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0552 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0552Mark01]; decide +kernel

theorem checkedPart1Row0552Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0552 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0552 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0552Mark02]; decide +kernel

theorem checkedPart1Row0552Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0552 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0552 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0552Mark03]; decide +kernel

theorem checkedPart1Row0552Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0552 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0552 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0552Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0552 : indexedFinalGate seedPart1Row0552 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0552) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0552Mark00, checkedPart1Row0552Mark01, checkedPart1Row0552Mark02, checkedPart1Row0552Mark03, checkedPart1Row0552Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0552

theorem checkedPart1Row0553Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0553 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0553 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0553Mark00]; decide +kernel

theorem checkedPart1Row0553Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0553 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0553 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0553Mark01]; decide +kernel

theorem checkedPart1Row0553Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0553 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0553 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0553Mark02]; decide +kernel

theorem checkedPart1Row0553Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0553 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0553 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0553Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0553 : indexedFinalGate seedPart1Row0553 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0553) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0553Mark00, checkedPart1Row0553Mark01, checkedPart1Row0553Mark02, checkedPart1Row0553Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0553

theorem checkedPart1Row0554Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0554 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0554 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0554Mark00]; decide +kernel

theorem checkedPart1Row0554Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0554 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0554 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0554Mark01]; decide +kernel

theorem checkedPart1Row0554Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0554 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0554 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0554Mark02]; decide +kernel

theorem checkedPart1Row0554Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0554 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0554 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0554Mark03]; decide +kernel

theorem checkedPart1Row0554Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0554 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0554 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0554Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0554 : indexedFinalGate seedPart1Row0554 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0554) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0554Mark00, checkedPart1Row0554Mark01, checkedPart1Row0554Mark02, checkedPart1Row0554Mark03, checkedPart1Row0554Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0554

theorem checkedPart1Row0555Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0555 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0555 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0555Mark00]; decide +kernel

theorem checkedPart1Row0555Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0555 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0555 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0555Mark01]; decide +kernel

theorem checkedPart1Row0555Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0555 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0555 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0555Mark02]; decide +kernel

theorem checkedPart1Row0555Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0555 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0555 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0555Mark03]; decide +kernel

theorem checkedPart1Row0555Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0555 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0555 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0555Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0555 : indexedFinalGate seedPart1Row0555 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0555) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0555Mark00, checkedPart1Row0555Mark01, checkedPart1Row0555Mark02, checkedPart1Row0555Mark03, checkedPart1Row0555Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0555

theorem checkedPart1Row0556Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0556 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0556 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0556Mark00]; decide +kernel

theorem checkedPart1Row0556Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0556 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0556 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0556Mark01]; decide +kernel

theorem checkedPart1Row0556Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0556 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0556 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0556Mark02]; decide +kernel

theorem checkedPart1Row0556Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0556 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0556 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0556Mark03]; decide +kernel

theorem checkedPart1Row0556Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0556 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0556 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0556Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0556 : indexedFinalGate seedPart1Row0556 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0556) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0556Mark00, checkedPart1Row0556Mark01, checkedPart1Row0556Mark02, checkedPart1Row0556Mark03, checkedPart1Row0556Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0556

theorem checkedPart1Row0557Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0557 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0557 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0557Mark00]; decide +kernel

theorem checkedPart1Row0557Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0557 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0557 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0557Mark01]; decide +kernel

theorem checkedPart1Row0557Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0557 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0557 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0557Mark02]; decide +kernel

theorem checkedPart1Row0557Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0557 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0557 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0557Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0557 : indexedFinalGate seedPart1Row0557 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0557) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0557Mark00, checkedPart1Row0557Mark01, checkedPart1Row0557Mark02, checkedPart1Row0557Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0557

theorem checkedPart1Row0558Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0558 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0558 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0558Mark00]; decide +kernel

theorem checkedPart1Row0558Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0558 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0558 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0558Mark01]; decide +kernel

theorem checkedPart1Row0558Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0558 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0558 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0558Mark02]; decide +kernel

theorem checkedPart1Row0558Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0558 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0558 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0558Mark03]; decide +kernel

theorem checkedPart1Row0558Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0558 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0558 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0558Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0558 : indexedFinalGate seedPart1Row0558 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0558) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0558Mark00, checkedPart1Row0558Mark01, checkedPart1Row0558Mark02, checkedPart1Row0558Mark03, checkedPart1Row0558Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0558

theorem checkedPart1Row0559Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0559 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0559 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0559Mark00]; decide +kernel

theorem checkedPart1Row0559Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0559 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0559 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0559Mark01]; decide +kernel

theorem checkedPart1Row0559Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0559 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0559 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0559Mark02]; decide +kernel

theorem checkedPart1Row0559Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0559 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0559 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0559Mark03]; decide +kernel

theorem checkedPart1Row0559Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0559 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0559 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0559Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0559 : indexedFinalGate seedPart1Row0559 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0559) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0559Mark00, checkedPart1Row0559Mark01, checkedPart1Row0559Mark02, checkedPart1Row0559Mark03, checkedPart1Row0559Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0559

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
