module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window11944 : List Rows :=
  []

theorem original_residual_part1_window_11944_12200 :
    (((second.drop 2944).take 256).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window11944 := rfl

#print axioms original_residual_part1_window_11944_12200

theorem original_checked_part1_window_11944_12200 : ((second.drop 2944).take 256).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_11944_12200, residualRowsPart1Window11944, List.all_nil]

#print axioms original_checked_part1_window_11944_12200

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
