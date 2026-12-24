module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window12200 : List Rows :=
  []

theorem original_residual_part1_window_12200_12360 :
    (((second.drop 3200).take 160).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window12200 := rfl

#print axioms original_residual_part1_window_12200_12360

theorem original_checked_part1_window_12200_12360 : ((second.drop 3200).take 160).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_12200_12360, residualRowsPart1Window12200, List.all_nil]

#print axioms original_checked_part1_window_12200_12360

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
