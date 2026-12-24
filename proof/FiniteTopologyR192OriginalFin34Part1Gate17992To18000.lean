module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window17992 : List Rows :=
  []

theorem original_residual_part1_window_17992_18000 :
    (((second.drop 8992).take 8).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window17992 := rfl

#print axioms original_residual_part1_window_17992_18000

theorem original_checked_part1_window_17992_18000 : ((second.drop 8992).take 8).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_17992_18000, residualRowsPart1Window17992, List.all_nil]

#print axioms original_checked_part1_window_17992_18000

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
