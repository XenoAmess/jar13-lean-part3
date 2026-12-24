module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRows4552Window4584 : List Rows :=
  []

theorem original_residual_4552_window_4584 :
    ((((first.drop 4552).drop 32).take 32).filter (fun row => !indexedCoreGate row)) = residualRows4552Window4584 := rfl

#print axioms original_residual_4552_window_4584

theorem original_4552_window_4584_checked : (((first.drop 4552).drop 32).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_4552_window_4584, residualRows4552Window4584, List.all_nil]

#print axioms original_4552_window_4584_checked

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
