module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart0Window5960 : List Rows :=
  []

theorem original_residual_part0_window_5960_6120 :
    (((first.drop 5960).take 160).filter (fun row => !indexedCoreGate row)) = residualRowsPart0Window5960 := rfl

#print axioms original_residual_part0_window_5960_6120

theorem original_checked_part0_window_5960_6120 : ((first.drop 5960).take 160).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part0_window_5960_6120, residualRowsPart0Window5960, List.all_nil]

#print axioms original_checked_part0_window_5960_6120

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
