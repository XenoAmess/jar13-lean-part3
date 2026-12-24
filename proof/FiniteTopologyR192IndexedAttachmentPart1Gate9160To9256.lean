module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window9160 : List Rows :=
  [[3128, 4048, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4048, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4048, 4072, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4048, 4072, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4048, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4048, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4072, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4072, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4072, 768, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4072, 2816, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4072, 2304, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4072, 3328, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4072, 3072, 3840, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part1_window_9160_9256 :
    (((second.drop 160).take 96).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart1Window9160 := rfl

#print axioms original_residual_part1_window_9160_9256

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
