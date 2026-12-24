module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart2Window19664 : List Rows :=
  []

theorem original_residual_part2_window_19664_19728 :
    (((third.drop 1664).take 64).filter (fun row => !indexedCoreGate row)) = residualRowsPart2Window19664 := rfl

#print axioms original_residual_part2_window_19664_19728

theorem original_checked_part2_window_19664_19728 : ((third.drop 1664).take 64).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part2_window_19664_19728, residualRowsPart2Window19664, List.all_nil]

#print axioms original_checked_part2_window_19664_19728

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
