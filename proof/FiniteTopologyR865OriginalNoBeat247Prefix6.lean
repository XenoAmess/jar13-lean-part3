module

public import FiniteTopologyR490ArchivedNoBeatStreamingPrefixes

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open R490FloorChecks R490FloorChecks.DirectPrefix WeakDeletionLevelLayouts

set_option maxRecDepth 26000
set_option maxHeartbeats 0

theorem originalNoBeat247Base6 :
    R490FloorChecks.DirectPrefix.prefixCheckFast 12 2 7 7 [] [] [0, 0, 3, 3, 15, 15] = true := by
  apply R490FloorChecks.DirectPrefix.prefixCheckFast_of_pruned (by decide) (by decide)
  decide +kernel

#print axioms originalNoBeat247Base6

end FiniteTopology.WeakDeletionAddSixNoBeat
