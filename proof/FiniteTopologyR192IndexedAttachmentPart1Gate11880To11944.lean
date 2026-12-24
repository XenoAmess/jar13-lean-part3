module

public import FiniteTopologyR192IndexedLayoutGate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsPart1Window11880 : List Rows :=
  [[3128, 3008, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3128, 4032, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4032, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4032, 4088, 2560, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4032, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4032, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4032, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem original_residual_part1_window_11880_11944 :
    (((second.drop 2880).take 64).filter
      (fun row => !indexedCoreGate row)) = residualRowsPart1Window11880 := rfl

#print axioms original_residual_part1_window_11880_11944

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
