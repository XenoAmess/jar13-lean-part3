module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart0Window7304 : List Rows :=
  []

theorem original_residual_part0_window_7304_7400 :
    (((first.drop 7304).take 96).filter (fun row => !indexedCoreGate row)) = residualRowsPart0Window7304 := rfl

#print axioms original_residual_part0_window_7304_7400

theorem original_checked_part0_window_7304_7400 : ((first.drop 7304).take 96).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  simp only [original_residual_part0_window_7304_7400, residualRowsPart0Window7304, List.all_nil]

#print axioms original_checked_part0_window_7304_7400

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
