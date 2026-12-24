module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window15400 : List Rows :=
  []

theorem original_residual_part1_window_15400_15432 :
    (((second.drop 6400).take 32).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window15400 := rfl

#print axioms original_residual_part1_window_15400_15432

theorem original_checked_part1_window_15400_15432 : ((second.drop 6400).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_15400_15432, residualRowsPart1Window15400, List.all_nil]

#print axioms original_checked_part1_window_15400_15432

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
