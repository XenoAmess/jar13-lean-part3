module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window13800 : List Rows :=
  []

theorem original_residual_part1_window_13800_13832 :
    (((second.drop 4800).take 32).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window13800 := rfl

#print axioms original_residual_part1_window_13800_13832

theorem original_checked_part1_window_13800_13832 : ((second.drop 4800).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_13800_13832, residualRowsPart1Window13800, List.all_nil]

#print axioms original_checked_part1_window_13800_13832

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
