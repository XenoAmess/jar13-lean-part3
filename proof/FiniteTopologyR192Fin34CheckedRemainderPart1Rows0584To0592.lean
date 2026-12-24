module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0584To0592
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0584Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0584 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0584 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0584Mark00]; decide +kernel

theorem checkedPart1Row0584Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0584 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0584 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0584Mark01]; decide +kernel

theorem checkedPart1Row0584Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0584 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0584 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0584Mark02]; decide +kernel

theorem checkedPart1Row0584Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0584 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0584 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0584Mark03]; decide +kernel

theorem checkedPart1Row0584Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0584 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0584 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0584Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0584 : indexedFinalGate seedPart1Row0584 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0584) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0584Mark00, checkedPart1Row0584Mark01, checkedPart1Row0584Mark02, checkedPart1Row0584Mark03, checkedPart1Row0584Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0584

theorem checkedPart1Row0585Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0585 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0585 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0585Mark00]; decide +kernel

theorem checkedPart1Row0585Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0585 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0585 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0585Mark01]; decide +kernel

theorem checkedPart1Row0585Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0585 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0585 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0585Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0585 : indexedFinalGate seedPart1Row0585 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0585) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0585Mark00, checkedPart1Row0585Mark01, checkedPart1Row0585Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0585

theorem checkedPart1Row0586Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0586 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0586 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0586Mark00]; decide +kernel

theorem checkedPart1Row0586Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0586 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0586 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0586Mark01]; decide +kernel

theorem checkedPart1Row0586Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0586 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0586 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0586Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0586 : indexedFinalGate seedPart1Row0586 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0586) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0586Mark00, checkedPart1Row0586Mark01, checkedPart1Row0586Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0586

theorem checkedPart1Row0587Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0587 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0587 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0587Mark00]; decide +kernel

theorem checkedPart1Row0587Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0587 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0587 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0587Mark01]; decide +kernel

theorem checkedPart1Row0587Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0587 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0587 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0587Mark02]; decide +kernel

theorem checkedPart1Row0587Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0587 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0587 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0587Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0587 : indexedFinalGate seedPart1Row0587 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0587) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0587Mark00, checkedPart1Row0587Mark01, checkedPart1Row0587Mark02, checkedPart1Row0587Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0587

theorem checkedPart1Row0588Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0588 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0588 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0588Mark00]; decide +kernel

theorem checkedPart1Row0588Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0588 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0588 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0588Mark01]; decide +kernel

theorem checkedPart1Row0588Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0588 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0588 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0588Mark02]; decide +kernel

theorem checkedPart1Row0588Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0588 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0588 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0588Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0588 : indexedFinalGate seedPart1Row0588 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0588) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0588Mark00, checkedPart1Row0588Mark01, checkedPart1Row0588Mark02, checkedPart1Row0588Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0588

theorem checkedPart1Row0589Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0589 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0589 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0589Mark00]; decide +kernel

theorem checkedPart1Row0589Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0589 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0589 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0589Mark01]; decide +kernel

theorem checkedPart1Row0589Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0589 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0589 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0589Mark02]; decide +kernel

theorem checkedPart1Row0589Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0589 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0589 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0589Mark03]; decide +kernel

theorem checkedPart1Row0589Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0589 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0589 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0589Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0589 : indexedFinalGate seedPart1Row0589 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0589) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0589Mark00, checkedPart1Row0589Mark01, checkedPart1Row0589Mark02, checkedPart1Row0589Mark03, checkedPart1Row0589Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0589

theorem checkedPart1Row0590Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0590 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0590 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0590Mark00]; decide +kernel

theorem checkedPart1Row0590Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0590 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0590 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0590Mark01]; decide +kernel

theorem checkedPart1Row0590Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0590 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0590 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0590Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0590 : indexedFinalGate seedPart1Row0590 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0590) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0590Mark00, checkedPart1Row0590Mark01, checkedPart1Row0590Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0590

theorem checkedPart1Row0591Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0591 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0591 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0591Mark00]; decide +kernel

theorem checkedPart1Row0591Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0591 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0591 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0591Mark01]; decide +kernel

theorem checkedPart1Row0591Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0591 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0591 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0591Mark02]; decide +kernel

theorem checkedPart1Row0591Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0591 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0591 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0591Mark03]; decide +kernel

theorem indexed_final_gate_part1_row_0591 : indexedFinalGate seedPart1Row0591 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0591) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0591Mark00, checkedPart1Row0591Mark01, checkedPart1Row0591Mark02, checkedPart1Row0591Mark03, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0591

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
