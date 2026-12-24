module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window10248 : List Rows :=
  [[3192, 3040, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3192, 4064, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4064, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4064, 3992, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4064, 3992, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4064, 3992, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4064, 3992, 3584, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part1_window_10248_10312 :
    (((second.drop 1248).take 64).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart1Window10248 := rfl

#print axioms original_residual_part1_window_10248_10312

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
