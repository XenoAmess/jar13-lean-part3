module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart2Window20688 : List Rows :=
  []

theorem original_residual_part2_window_20688_20944 :
    (((third.drop 2688).take 256).filter (fun row => !indexedCoreGate row)) = residualRowsPart2Window20688 := rfl

#print axioms original_residual_part2_window_20688_20944

theorem original_checked_part2_window_20688_20944 : ((third.drop 2688).take 256).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part2_window_20688_20944, residualRowsPart2Window20688, List.all_nil]

#print axioms original_checked_part2_window_20688_20944

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
