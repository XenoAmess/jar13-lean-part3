module

public import FiniteTopologyR192Fin34PureRemainder4808Rows008To012
public import FiniteTopologyR192Fin34MarkedDescriptorBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row008Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row008 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row008 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row008Mark00] <;> decide +kernel

theorem checked4808Row008Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row008 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row008 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row008Mark01] <;> decide +kernel

theorem checked4808Row008Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row008 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row008 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row008Mark02] <;> decide +kernel

theorem checked4808Row008Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row008 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row008 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row008Mark03] <;> decide +kernel

theorem indexed_final_gate_4808_row_008 : indexedFinalGate seed4808Row008 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row008) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row008Mark00, checked4808Row008Mark01, checked4808Row008Mark02, checked4808Row008Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_008

theorem checked4808Row009Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row009 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row009 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row009Mark00] <;> decide +kernel

theorem checked4808Row009Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row009 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row009 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row009Mark01] <;> decide +kernel

theorem checked4808Row009Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row009 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row009 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row009Mark02] <;> decide +kernel

theorem checked4808Row009Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row009 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row009 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row009Mark04] <;> decide +kernel

theorem indexed_final_gate_4808_row_009 : indexedFinalGate seed4808Row009 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row009) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row009Mark00, checked4808Row009Mark01, checked4808Row009Mark02, checked4808Row009Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_009

theorem checked4808Row010Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row010 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row010 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row010Mark00] <;> decide +kernel

theorem checked4808Row010Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row010 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row010 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row010Mark01] <;> decide +kernel

theorem checked4808Row010Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row010 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row010 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row010Mark02] <;> decide +kernel

theorem checked4808Row010Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row010 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row010 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row010Mark03] <;> decide +kernel

theorem checked4808Row010Mark04 :
    (beatInsertionDescriptorsAtDominator seed4808Row010 (4 : Fin 12)).all
      (markAcceptedIndexed seed4808Row010 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row010Mark04] <;> decide +kernel

theorem indexed_final_gate_4808_row_010 : indexedFinalGate seed4808Row010 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row010) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row010Mark00, checked4808Row010Mark01, checked4808Row010Mark02, checked4808Row010Mark03, checked4808Row010Mark04, Bool.true_and]

#print axioms indexed_final_gate_4808_row_010

theorem checked4808Row011Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row011 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row011 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row011Mark00] <;> decide +kernel

theorem checked4808Row011Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row011 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row011 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row011Mark01] <;> decide +kernel

theorem checked4808Row011Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row011 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row011 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row011Mark02] <;> decide +kernel

theorem indexed_final_gate_4808_row_011 : indexedFinalGate seed4808Row011 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row011) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row011Mark00, checked4808Row011Mark01, checked4808Row011Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_011

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
