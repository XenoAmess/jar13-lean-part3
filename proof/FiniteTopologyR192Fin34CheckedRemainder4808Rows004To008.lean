module

public import FiniteTopologyR192Fin34PureRemainder4808Rows004To008
public import FiniteTopologyR192Fin34MarkedDescriptorBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row004Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row004 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row004 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row004Mark00] <;> decide +kernel

theorem checked4808Row004Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row004 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row004 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row004Mark01] <;> decide +kernel

theorem checked4808Row004Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row004 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row004 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row004Mark02] <;> decide +kernel

theorem checked4808Row004Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row004 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row004 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row004Mark04] <;> decide +kernel

theorem indexed_final_gate_4808_row_004 : indexedFinalGate seed4808Row004 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row004) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row004Mark00, checked4808Row004Mark01, checked4808Row004Mark02, checked4808Row004Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_004

theorem checked4808Row005Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row005 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row005 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row005Mark00] <;> decide +kernel

theorem checked4808Row005Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row005 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row005 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row005Mark01] <;> decide +kernel

theorem checked4808Row005Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row005 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row005 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row005Mark02] <;> decide +kernel

theorem checked4808Row005Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row005 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row005 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row005Mark03] <;> decide +kernel

theorem checked4808Row005Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row005 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row005 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row005Mark04] <;> decide +kernel

theorem indexed_final_gate_4808_row_005 : indexedFinalGate seed4808Row005 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row005) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row005Mark00, checked4808Row005Mark01, checked4808Row005Mark02, checked4808Row005Mark03, checked4808Row005Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_005

theorem checked4808Row006Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row006 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row006 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row006Mark00] <;> decide +kernel

theorem checked4808Row006Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row006 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row006 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row006Mark01] <;> decide +kernel

theorem checked4808Row006Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row006 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row006 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row006Mark02] <;> decide +kernel

theorem indexed_final_gate_4808_row_006 : indexedFinalGate seed4808Row006 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row006) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row006Mark00, checked4808Row006Mark01, checked4808Row006Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_006

theorem checked4808Row007Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row007 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row007 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row007Mark00] <;> decide +kernel

theorem checked4808Row007Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row007 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row007 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row007Mark01] <;> decide +kernel

theorem checked4808Row007Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row007 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row007 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row007Mark02] <;> decide +kernel

theorem indexed_final_gate_4808_row_007 : indexedFinalGate seed4808Row007 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row007) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row007Mark00, checked4808Row007Mark01, checked4808Row007Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_007

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
