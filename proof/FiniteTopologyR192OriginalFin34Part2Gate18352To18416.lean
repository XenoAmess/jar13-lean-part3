module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart2Window18352 : List Rows :=
  []

theorem original_residual_part2_window_18352_18416 :
    (((third.drop 352).take 64).filter (fun row => !indexedCoreGate row)) = residualRowsPart2Window18352 := rfl

#print axioms original_residual_part2_window_18352_18416

theorem original_checked_part2_window_18352_18416 : ((third.drop 352).take 64).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part2_window_18352_18416, residualRowsPart2Window18352, List.all_nil]

#print axioms original_checked_part2_window_18352_18416

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
