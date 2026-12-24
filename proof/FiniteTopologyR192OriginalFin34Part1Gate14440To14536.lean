module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window14440 : List Rows :=
  []

theorem original_residual_part1_window_14440_14536 :
    (((second.drop 5440).take 96).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window14440 := rfl

#print axioms original_residual_part1_window_14440_14536

theorem original_checked_part1_window_14440_14536 : ((second.drop 5440).take 96).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_14440_14536, residualRowsPart1Window14440, List.all_nil]

#print axioms original_checked_part1_window_14440_14536

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
