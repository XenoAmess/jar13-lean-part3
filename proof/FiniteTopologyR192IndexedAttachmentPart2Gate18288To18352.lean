module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart2Window18288 : List Rows :=
  [[3184, 4008, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3696, 4008, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3696, 4008, 4056, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3696, 4008, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4008, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4008, 4056, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4008, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4008, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4008, 4056, 768, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4008, 4056, 2816, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4008, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4008, 4056, 2304, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4008, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part2_window_18288_18352 :
    (((third.drop 288).take 64).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart2Window18288 := rfl

#print axioms original_residual_part2_window_18288_18352

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
