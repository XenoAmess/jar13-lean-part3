module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window15176 : List Rows :=
  [[3192, 4016, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4016, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4016, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3128, 4080, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4080, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4080, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4080, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4080, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4080, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4080, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4080, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4080, 4056, 3840, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4080, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4080, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4080, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4080, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4080, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4080, 4056, 3840, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4080, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4080, 4056, 3968, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4080, 4056, 3968, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4080, 4056, 3968, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4080, 4056, 3968, 3968, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part1_window_15176_15304 :
    (((second.drop 6176).take 128).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart1Window15176 := rfl

#print axioms original_residual_part1_window_15176_15304

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
