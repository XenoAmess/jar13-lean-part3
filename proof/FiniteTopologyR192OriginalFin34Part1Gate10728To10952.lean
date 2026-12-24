module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window10728 : List Rows :=
  []

theorem original_residual_part1_window_10728_10952 :
    (((second.drop 1728).take 224).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window10728 := rfl

#print axioms original_residual_part1_window_10728_10952

theorem original_checked_part1_window_10728_10952 : ((second.drop 1728).take 224).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_10728_10952, residualRowsPart1Window10728, List.all_nil]

#print axioms original_checked_part1_window_10728_10952

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
