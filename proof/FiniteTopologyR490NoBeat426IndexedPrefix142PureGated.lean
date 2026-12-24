module

public import FiniteTopologyR490NoBeat426IndexedPrefix142PureGatedJoinBlock8
public import FiniteTopologyR490NoBeatCoverLightIndexSound

@[expose] public section

namespace FiniteTopology.R490FloorChecks

set_option maxRecDepth 25000
set_option maxHeartbeats 0


open CoverGate WeakDeletionLevelLayouts

def archive426GatedBaseAt142 : List Nat := [0, 0, 0, 0, 15, 15]

theorem original426GatedPrefixAddress142 :
    (((prefixes 4 2).toArray.extract 120 143)[22]?) =
      some archive426GatedBaseAt142 := by
  decide +kernel

theorem original426GatedPrefixCheck142 :
    prefixCheckCovered 11 4 6 6
      NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys archive426GatedBaseAt142 = true := by
  apply prefixCheckCovered_of_feasibility (by decide) (by decide)

  rw [← coverIndexedCheck_eq Light.noBeat12LargeSourceIndex_eq Light.noBeat12LargeTargetIndex_eq]
  exact Light.archive426Gated142AfterRoot

#print axioms original426GatedPrefixAddress142
#print axioms original426GatedPrefixCheck142


end FiniteTopology.R490FloorChecks
