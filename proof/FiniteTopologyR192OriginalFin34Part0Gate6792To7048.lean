module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart0Window6792 : List Rows :=
  []

theorem original_residual_part0_window_6792_7048 :
    (((first.drop 6792).take 256).filter (fun row => !indexedCoreGate row)) = residualRowsPart0Window6792 := rfl

#print axioms original_residual_part0_window_6792_7048

theorem original_checked_part0_window_6792_7048 : ((first.drop 6792).take 256).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part0_window_6792_7048, residualRowsPart0Window6792, List.all_nil]

#print axioms original_checked_part0_window_6792_7048

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
