module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart0Window8872 : List Rows :=
  []

theorem original_residual_part0_window_8872_9000 :
    (((first.drop 8872).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsPart0Window8872 := rfl

#print axioms original_residual_part0_window_8872_9000

theorem original_checked_part0_window_8872_9000 : ((first.drop 8872).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part0_window_8872_9000, residualRowsPart0Window8872, List.all_nil]

#print axioms original_checked_part0_window_8872_9000

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
