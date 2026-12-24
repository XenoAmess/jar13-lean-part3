module

public import FiniteTopologyR192Fin34IndexedBucketBridge
import all FiniteTopologyLSWeakDeletionLevelLayouts
import all FiniteTopologyR192ThreeMinimaTwoMiddleFourReplay

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem original_checked_part0_window_2248_2760 :
    ((first.drop 2248).take 512).all coveredCached = true := by
  rw [show coveredCached = covered from funext coveredCached_eq,
      ← show coveredIndexed = covered from funext coveredIndexed_eq]
  decide +kernel

#print axioms original_checked_part0_window_2248_2760

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
