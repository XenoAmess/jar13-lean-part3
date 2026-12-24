module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window15432 : List Rows :=
  [[3128, 4048, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4048, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4048, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4048, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4048, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part1_window_15432_15496 :
    (((second.drop 6432).take 64).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart1Window15432 := rfl

#print axioms original_residual_part1_window_15432_15496

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
