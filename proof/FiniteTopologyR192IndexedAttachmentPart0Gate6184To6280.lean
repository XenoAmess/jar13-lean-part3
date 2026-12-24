module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart0Window6184 : List Rows :=
  [[3176, 3992, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 3992, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 3992, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 3992, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4080, 768, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4080, 2816, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4080, 2304, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4080, 3328, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part0_window_6184_6280 :
    (((first.drop 6184).take 96).filter (fun row => !indexedCoreGate row)) = residualRowsPart0Window6184 := rfl

#print axioms original_residual_part0_window_6184_6280

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
