module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart0Window8616 : List Rows :=
  []

theorem original_residual_part0_window_8616_8872 :
    (((first.drop 8616).take 256).filter (fun row => !indexedCoreGate row)) = residualRowsPart0Window8616 := rfl

#print axioms original_residual_part0_window_8616_8872

theorem original_checked_part0_window_8616_8872 : ((first.drop 8616).take 256).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part0_window_8616_8872, residualRowsPart0Window8616, List.all_nil]

#print axioms original_checked_part0_window_8616_8872

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
