module

public import FiniteTopologyR192Fin34PureRemainderPart1Rows0656To0659
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart1Row0656Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0656 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0656 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0656Mark00]; decide +kernel

theorem checkedPart1Row0656Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0656 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0656 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0656Mark01]; decide +kernel

theorem checkedPart1Row0656Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0656 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0656 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0656Mark02]; decide +kernel

theorem checkedPart1Row0656Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0656 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0656 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0656Mark03]; decide +kernel

theorem checkedPart1Row0656Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0656 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0656 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0656Mark04]; decide +kernel

theorem indexed_final_gate_part1_row_0656 : indexedFinalGate seedPart1Row0656 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0656) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0656Mark00, checkedPart1Row0656Mark01, checkedPart1Row0656Mark02, checkedPart1Row0656Mark03, checkedPart1Row0656Mark04, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0656

theorem checkedPart1Row0657Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0657 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0657 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0657Mark00]; decide +kernel

theorem checkedPart1Row0657Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0657 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0657 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0657Mark01]; decide +kernel

theorem checkedPart1Row0657Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0657 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0657 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0657Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0657 : indexedFinalGate seedPart1Row0657 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0657) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0657Mark00, checkedPart1Row0657Mark01, checkedPart1Row0657Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0657

theorem checkedPart1Row0658Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0658 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0658 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0658Mark00]; decide +kernel

theorem checkedPart1Row0658Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0658 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0658 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0658Mark01]; decide +kernel

theorem checkedPart1Row0658Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart1Row0658 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart1Row0658 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart1Row0658Mark02]; decide +kernel

theorem indexed_final_gate_part1_row_0658 : indexedFinalGate seedPart1Row0658 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart1Row0658) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart1Row0658Mark00, checkedPart1Row0658Mark01, checkedPart1Row0658Mark02, Bool.true_and]

#print axioms indexed_final_gate_part1_row_0658

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
