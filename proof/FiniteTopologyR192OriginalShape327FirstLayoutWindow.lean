module

public import FiniteTopologyR192ThreeMinimaTwoMiddleFourReplay
import all FiniteTopologyLSWeakDeletionLevelLayouts
import all FiniteTopologyR192ThreeMinimaTwoMiddleFourReplay

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000
set_option maxHeartbeats 0

/-- First eight coordinates of part zero in the original 9,000-entry partition. -/
theorem original_checked_part0_start :
    (first.take 8).all coveredCached = true := by
  decide +kernel

#print axioms original_checked_part0_start

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
