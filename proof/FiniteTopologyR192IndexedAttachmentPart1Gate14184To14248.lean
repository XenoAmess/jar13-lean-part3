module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window14184 : List Rows :=
  [[3176, 3984, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 3984, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 3984, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 3984, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part1_window_14184_14248 :
    (((second.drop 5184).take 64).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart1Window14184 := rfl

#print axioms original_residual_part1_window_14184_14248

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
