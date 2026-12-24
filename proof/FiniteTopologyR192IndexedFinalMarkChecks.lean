module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

theorem indexed_final_gate_of_relevant_marks (seed : Rows)
    (checked : ((List.finRange 12).filter (meetsPeakThreshold 3 seed)).all
      (fun mark => (beatInsertionDescriptorsAtDominator seed mark).all
        (markAcceptedIndexed seed mark)) = true) :
    indexedFinalGate seed = true := by
  apply List.all_eq_true.mpr
  intro mark listed
  cases threshold : meetsPeakThreshold 3 seed mark with
  | false => simp [threshold]
  | true =>
    have relevant : mark ∈ (List.finRange 12).filter (meetsPeakThreshold 3 seed) :=
      List.mem_filter.mpr ⟨listed, threshold⟩
    simpa only [threshold, Bool.not_true, Bool.false_or] using
      List.all_eq_true.mp checked mark relevant

#print axioms indexed_final_gate_of_relevant_marks

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor