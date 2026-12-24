module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart0Window6152 : List Rows :=
  []

theorem original_residual_part0_window_6152_6184 :
    (((first.drop 6152).take 32).filter (fun row => !indexedCoreGate row)) = residualRowsPart0Window6152 := rfl

#print axioms original_residual_part0_window_6152_6184

theorem original_checked_part0_window_6152_6184 : ((first.drop 6152).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part0_window_6152_6184, residualRowsPart0Window6152, List.all_nil]

#print axioms original_checked_part0_window_6152_6184

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
