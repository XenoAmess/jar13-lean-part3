module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart2Window18000 : List Rows :=
  []

theorem original_residual_part2_window_18000_18256 :
    (((third.drop 0).take 256).filter (fun row => !indexedCoreGate row)) = residualRowsPart2Window18000 := rfl

#print axioms original_residual_part2_window_18000_18256

theorem original_checked_part2_window_18000_18256 : ((third.drop 0).take 256).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part2_window_18000_18256, residualRowsPart2Window18000, List.all_nil]

#print axioms original_checked_part2_window_18000_18256

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
