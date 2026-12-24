module

public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residual4552Seed02 : Rows := [3640, 4040, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0]

theorem indexed_marks_4552_seed_02 :
    ((List.finRange 12).filter (meetsPeakThreshold 3 residual4552Seed02)) = ([0, 1, 2] : List (Fin 12)) := rfl

theorem indexed_attachment_4552_seed_02_pin_00 :
    (beatInsertionDescriptorsAtDominator residual4552Seed02 (0 : Fin 12)).all
      (markAcceptedIndexed residual4552Seed02 0) = true := by
  decide +kernel

theorem indexed_attachment_4552_seed_02_pin_01 :
    (beatInsertionDescriptorsAtDominator residual4552Seed02 (1 : Fin 12)).all
      (markAcceptedIndexed residual4552Seed02 1) = true := by
  decide +kernel

theorem indexed_attachment_4552_seed_02_pin_02 :
    (beatInsertionDescriptorsAtDominator residual4552Seed02 (2 : Fin 12)).all
      (markAcceptedIndexed residual4552Seed02 2) = true := by
  decide +kernel

theorem indexed_final_gate_4552_seed_02 : indexedFinalGate residual4552Seed02 = true := by
  apply indexed_final_gate_of_relevant_marks
  rw [indexed_marks_4552_seed_02]
  simp only [List.all_cons, List.all_nil, indexed_attachment_4552_seed_02_pin_00, indexed_attachment_4552_seed_02_pin_01, indexed_attachment_4552_seed_02_pin_02, Bool.true_and]

#print axioms indexed_final_gate_4552_seed_02

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
