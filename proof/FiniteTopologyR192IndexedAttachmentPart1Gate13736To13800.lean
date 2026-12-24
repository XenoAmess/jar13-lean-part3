module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window13736 : List Rows :=
  [[3176, 4016, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 4016, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 4016, 4056, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 4016, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4016, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4016, 4056, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4016, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4016, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4016, 4056, 768, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4016, 4056, 2816, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4016, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4016, 4056, 2304, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4016, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part1_window_13736_13800 :
    (((second.drop 4736).take 64).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart1Window13736 := rfl

#print axioms original_residual_part1_window_13736_13800

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
