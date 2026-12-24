module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart0Window6280 : List Rows :=
  []

theorem original_residual_part0_window_6280_6312 :
    (((first.drop 6280).take 32).filter (fun row => !indexedCoreGate row)) = residualRowsPart0Window6280 := rfl

#print axioms original_residual_part0_window_6280_6312

theorem original_checked_part0_window_6280_6312 : ((first.drop 6280).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part0_window_6280_6312, residualRowsPart0Window6280, List.all_nil]

#print axioms original_checked_part0_window_6280_6312

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
