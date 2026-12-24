module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window16968 : List Rows :=
  []

theorem original_residual_part1_window_16968_17032 :
    (((second.drop 7968).take 64).filter (fun row => !indexedCoreGate row)) = residualRowsPart1Window16968 := rfl

#print axioms original_residual_part1_window_16968_17032

theorem original_checked_part1_window_16968_17032 : ((second.drop 7968).take 64).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part1_window_16968_17032, residualRowsPart1Window16968, List.all_nil]

#print axioms original_checked_part1_window_16968_17032

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
