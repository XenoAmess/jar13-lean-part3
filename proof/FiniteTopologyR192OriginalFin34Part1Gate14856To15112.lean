module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window14856 : List Rows :=
  []

theorem original_residual_part1_window_14856_15112 :
    (((second.drop 5856).take 256).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window14856 := rfl

#print axioms original_residual_part1_window_14856_15112

theorem original_checked_part1_window_14856_15112 : ((second.drop 5856).take 256).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_14856_15112, residualRowsPart1Window14856, List.all_nil]

#print axioms original_checked_part1_window_14856_15112

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
