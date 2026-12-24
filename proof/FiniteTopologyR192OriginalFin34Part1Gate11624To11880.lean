module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window11624 : List Rows :=
  []

theorem original_residual_part1_window_11624_11880 :
    (((second.drop 2624).take 256).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window11624 := rfl

#print axioms original_residual_part1_window_11624_11880

theorem original_checked_part1_window_11624_11880 : ((second.drop 2624).take 256).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_11624_11880, residualRowsPart1Window11624, List.all_nil]

#print axioms original_checked_part1_window_11624_11880

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
