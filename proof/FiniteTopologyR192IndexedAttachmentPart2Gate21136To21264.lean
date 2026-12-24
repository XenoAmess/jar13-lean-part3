module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart2Window21136 : List Rows :=
  [[480, 3608, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [2528, 3608, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [992, 3608, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [992, 3608, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [992, 3608, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [480, 3608, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [2528, 3608, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [224, 3864, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [2272, 3864, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3296, 3864, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [736, 3864, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [2784, 3864, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3808, 3864, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3808, 3864, 4088, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [736, 3864, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [2784, 3864, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3808, 3864, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [736, 3864, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [2784, 3864, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3808, 3864, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [224, 3864, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [2272, 3864, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3296, 3864, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3808, 3864, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part2_window_21136_21264 :
    (((third.drop 3136).take 128).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart2Window21136 := rfl

#print axioms original_residual_part2_window_21136_21264

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
