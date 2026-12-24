module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window11112 : List Rows :=
  []

theorem original_residual_part1_window_11112_11368 :
    (((second.drop 2112).take 256).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window11112 := rfl

#print axioms original_residual_part1_window_11112_11368

theorem original_checked_part1_window_11112_11368 : ((second.drop 2112).take 256).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_11112_11368, residualRowsPart1Window11112, List.all_nil]

#print axioms original_checked_part1_window_11112_11368

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
