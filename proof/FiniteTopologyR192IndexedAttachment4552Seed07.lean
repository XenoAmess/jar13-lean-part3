module

public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residual4552Seed07 : Rows := [3896, 4040, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0]

theorem indexed_marks_4552_seed_07 :
    ((List.finRange 12).filter (meetsPeakThreshold 3 residual4552Seed07)) = ([0, 1, 2] : List (Fin 12)) := rfl

theorem indexed_attachment_4552_seed_07_pin_00 :
    (beatInsertionDescriptorsAtDominator residual4552Seed07 (0 : Fin 12)).all
      (markAcceptedIndexed residual4552Seed07 0) = true := by
  decide +kernel

theorem indexed_attachment_4552_seed_07_pin_01 :
    (beatInsertionDescriptorsAtDominator residual4552Seed07 (1 : Fin 12)).all
      (markAcceptedIndexed residual4552Seed07 1) = true := by
  decide +kernel

theorem indexed_attachment_4552_seed_07_pin_02 :
    (beatInsertionDescriptorsAtDominator residual4552Seed07 (2 : Fin 12)).all
      (markAcceptedIndexed residual4552Seed07 2) = true := by
  decide +kernel

theorem indexed_final_gate_4552_seed_07 : indexedFinalGate residual4552Seed07 = true := by
  apply indexed_final_gate_of_relevant_marks
  rw [indexed_marks_4552_seed_07]
  simp only [List.all_cons, List.all_nil, indexed_attachment_4552_seed_07_pin_00, indexed_attachment_4552_seed_07_pin_01, indexed_attachment_4552_seed_07_pin_02, Bool.true_and]

#print axioms indexed_final_gate_4552_seed_07

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
