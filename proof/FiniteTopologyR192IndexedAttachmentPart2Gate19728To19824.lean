module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart2Window19728 : List Rows :=
  [[992, 3192, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3040, 3192, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [480, 3704, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [2528, 3704, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3552, 3704, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [992, 3704, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3040, 3704, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4064, 3704, 3992, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [2016, 3704, 3992, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4064, 3704, 3992, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [992, 3704, 3992, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3040, 3704, 3992, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4064, 3704, 3992, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [992, 3704, 3992, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3040, 3704, 3992, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4064, 3704, 3992, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [480, 3704, 3992, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [2528, 3704, 3992, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3552, 3704, 3992, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4064, 3704, 3992, 3584, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part2_window_19728_19824 :
    (((third.drop 1728).take 96).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart2Window19728 := rfl

#print axioms original_residual_part2_window_19728_19824

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
