module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window14056 : List Rows :=
  []

theorem original_residual_part1_window_14056_14184 :
    (((second.drop 5056).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window14056 := rfl

#print axioms original_residual_part1_window_14056_14184

theorem original_checked_part1_window_14056_14184 : ((second.drop 5056).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_14056_14184, residualRowsPart1Window14056, List.all_nil]

#print axioms original_checked_part1_window_14056_14184

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
