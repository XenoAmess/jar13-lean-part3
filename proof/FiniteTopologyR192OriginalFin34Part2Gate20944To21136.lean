module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart2Window20944 : List Rows :=
  []

theorem original_residual_part2_window_20944_21136 :
    (((third.drop 2944).take 192).filter (fun row => !indexedCoreGate row)) = residualRowsPart2Window20944 := rfl

#print axioms original_residual_part2_window_20944_21136

theorem original_checked_part2_window_20944_21136 : ((third.drop 2944).take 192).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part2_window_20944_21136, residualRowsPart2Window20944, List.all_nil]

#print axioms original_checked_part2_window_20944_21136

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
