module

public import FiniteTopologyR192Fin34PureRemainder4808Rows002To004
public import FiniteTopologyR192Fin34MarkedDescriptorBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row002Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row002 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row002 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row002Mark00] <;> decide +kernel

theorem checked4808Row002Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row002 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row002 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row002Mark01] <;> decide +kernel

theorem checked4808Row002Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row002 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row002 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row002Mark02] <;> decide +kernel

theorem indexed_final_gate_4808_row_002 : indexedFinalGate seed4808Row002 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row002) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row002Mark00, checked4808Row002Mark01, checked4808Row002Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_002

theorem checked4808Row003Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row003 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row003 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row003Mark00] <;> decide +kernel

theorem checked4808Row003Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row003 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row003 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row003Mark01] <;> decide +kernel

theorem checked4808Row003Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row003 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row003 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row003Mark02] <;> decide +kernel

theorem checked4808Row003Mark03 :
    (beatInsertionDescriptorsAtDominator seed4808Row003 (3 : Fin 12)).all
      (markAcceptedIndexed seed4808Row003 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [residual4808Row003Mark03] <;> decide +kernel

theorem indexed_final_gate_4808_row_003 : indexedFinalGate seed4808Row003 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row003) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row003Mark00, checked4808Row003Mark01, checked4808Row003Mark02, checked4808Row003Mark03, Bool.true_and]

#print axioms indexed_final_gate_4808_row_003

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
