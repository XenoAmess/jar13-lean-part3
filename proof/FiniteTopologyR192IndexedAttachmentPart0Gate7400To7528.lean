module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart0Window7400 : List Rows :=
  [[3192, 3992, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 3992, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 3992, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3128, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4056, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4056, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4080, 3840, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4080, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4080, 3840, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4080, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4080, 3968, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4080, 3968, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4080, 3968, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4080, 3968, 3968, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part0_window_7400_7528 :
    (((first.drop 7400).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsPart0Window7400 := rfl

#print axioms original_residual_part0_window_7400_7528

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
