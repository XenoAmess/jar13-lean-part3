module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRows4552Window4648 : List Rows :=
  [[3896, 4040, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4080, 768, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4080, 2816, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4080, 2304, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4080, 3328, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_4552_window_4648 :
    ((((first.drop 4552).drop 96).take 32).filter (fun row => !indexedCoreGate row)) = residualRows4552Window4648 := rfl

#print axioms original_residual_4552_window_4648

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
