module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window16136 : List Rows :=
  []

theorem original_residual_part1_window_16136_16392 :
    (((second.drop 7136).take 256).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window16136 := rfl

#print axioms original_residual_part1_window_16136_16392

theorem original_checked_part1_window_16136_16392 : ((second.drop 7136).take 256).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_16136_16392, residualRowsPart1Window16136, List.all_nil]

#print axioms original_checked_part1_window_16136_16392

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
