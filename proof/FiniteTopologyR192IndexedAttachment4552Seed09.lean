module

public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residual4552Seed09 : Rows := [3896, 4040, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0]

theorem indexed_marks_4552_seed_09 :
    ((List.finRange 12).filter (meetsPeakThreshold 3 residual4552Seed09)) = ([0, 1, 2, 4] : List (Fin 12)) := rfl

theorem indexed_attachment_4552_seed_09_pin_00 :
    (beatInsertionDescriptorsAtDominator residual4552Seed09 (0 : Fin 12)).all
      (markAcceptedIndexed residual4552Seed09 0) = true := by
  decide +kernel

theorem indexed_attachment_4552_seed_09_pin_01 :
    (beatInsertionDescriptorsAtDominator residual4552Seed09 (1 : Fin 12)).all
      (markAcceptedIndexed residual4552Seed09 1) = true := by
  decide +kernel

theorem indexed_attachment_4552_seed_09_pin_02 :
    (beatInsertionDescriptorsAtDominator residual4552Seed09 (2 : Fin 12)).all
      (markAcceptedIndexed residual4552Seed09 2) = true := by
  decide +kernel

theorem indexed_attachment_4552_seed_09_pin_04 :
    (beatInsertionDescriptorsAtDominator residual4552Seed09 (4 : Fin 12)).all
      (markAcceptedIndexed residual4552Seed09 4) = true := by
  decide +kernel

theorem indexed_final_gate_4552_seed_09 : indexedFinalGate residual4552Seed09 = true := by
  apply indexed_final_gate_of_relevant_marks
  rw [indexed_marks_4552_seed_09]
  simp only [List.all_cons, List.all_nil, indexed_attachment_4552_seed_09_pin_00, indexed_attachment_4552_seed_09_pin_01, indexed_attachment_4552_seed_09_pin_02, indexed_attachment_4552_seed_09_pin_04, Bool.true_and]

#print axioms indexed_final_gate_4552_seed_09

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
