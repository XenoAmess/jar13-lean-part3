module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window10568 : List Rows :=
  []

theorem original_residual_part1_window_10568_10696 :
    (((second.drop 1568).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window10568 := rfl

#print axioms original_residual_part1_window_10568_10696

theorem original_checked_part1_window_10568_10696 : ((second.drop 1568).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_10568_10696, residualRowsPart1Window10568, List.all_nil]

#print axioms original_checked_part1_window_10568_10696

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
