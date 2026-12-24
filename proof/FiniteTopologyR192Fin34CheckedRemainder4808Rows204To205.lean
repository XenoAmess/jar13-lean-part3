module

public import FiniteTopologyR192Fin34PureRemainder4808Rows204To205
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked4808Row204Mark00 :
    (beatInsertionDescriptorsAtDominator seed4808Row204 (0 : Fin 12)).all
      (markAcceptedIndexed seed4808Row204 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row204Mark00]; decide +kernel

theorem checked4808Row204Mark01 :
    (beatInsertionDescriptorsAtDominator seed4808Row204 (1 : Fin 12)).all
      (markAcceptedIndexed seed4808Row204 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row204Mark01]; decide +kernel

theorem checked4808Row204Mark02 :
    (beatInsertionDescriptorsAtDominator seed4808Row204 (2 : Fin 12)).all
      (markAcceptedIndexed seed4808Row204 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residual4808Row204Mark02]; decide +kernel

theorem indexed_final_gate_4808_row_204 : indexedFinalGate seed4808Row204 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seed4808Row204) =
      ([0, 1, 2] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checked4808Row204Mark00, checked4808Row204Mark01, checked4808Row204Mark02, Bool.true_and]

#print axioms indexed_final_gate_4808_row_204

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
