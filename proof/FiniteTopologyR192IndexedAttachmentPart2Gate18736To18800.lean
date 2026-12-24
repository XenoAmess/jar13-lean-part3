module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart2Window18736 : List Rows :=
  [[3184, 3976, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3696, 3976, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3696, 3976, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3696, 3976, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part2_window_18736_18800 :
    (((third.drop 736).take 64).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart2Window18736 := rfl

#print axioms original_residual_part2_window_18736_18800

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
