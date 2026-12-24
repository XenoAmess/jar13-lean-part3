module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window9064 : List Rows :=
  []

theorem original_residual_part1_window_9064_9160 :
    (((second.drop 64).take 96).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window9064 := rfl

#print axioms original_residual_part1_window_9064_9160

theorem original_checked_part1_window_9064_9160 : ((second.drop 64).take 96).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_9064_9160, residualRowsPart1Window9064, List.all_nil]

#print axioms original_checked_part1_window_9064_9160

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
