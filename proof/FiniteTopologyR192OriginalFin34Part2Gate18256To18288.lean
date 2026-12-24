module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart2Window18256 : List Rows :=
  []

theorem original_residual_part2_window_18256_18288 :
    (((third.drop 256).take 32).filter (fun row => !indexedCoreGate row)) = residualRowsPart2Window18256 := rfl

#print axioms original_residual_part2_window_18256_18288

theorem original_checked_part2_window_18256_18288 : ((third.drop 256).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part2_window_18256_18288, residualRowsPart2Window18256, List.all_nil]

#print axioms original_checked_part2_window_18256_18288

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
