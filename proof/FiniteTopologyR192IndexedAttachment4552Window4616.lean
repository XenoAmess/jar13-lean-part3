module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRows4552Window4616 : List Rows :=
  [[3128, 4040, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4040, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4040, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4040, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4040, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4040, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_4552_window_4616 :
    ((((first.drop 4552).drop 64).take 32).filter (fun row => !indexedCoreGate row)) = residualRows4552Window4616 := rfl

#print axioms original_residual_4552_window_4616

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
