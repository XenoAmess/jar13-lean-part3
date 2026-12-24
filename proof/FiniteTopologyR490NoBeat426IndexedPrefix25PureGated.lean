module

public import FiniteTopologyR490NoBeat426IndexedPrefix25PureGatedJoinBlock11
public import FiniteTopologyR490NoBeatCoverLightIndexSound

@[expose] public section

namespace FiniteTopology.R490FloorChecks

set_option maxRecDepth 25000
set_option maxHeartbeats 0


open CoverGate WeakDeletionLevelLayouts

def archive426GatedBaseAt25 : List Nat := [0, 0, 0, 0, 5, 23]

theorem original426GatedPrefixAddress25 :
    (((prefixes 4 2).toArray.extract 14 28)[11]?) =
      some archive426GatedBaseAt25 := by
  decide +kernel

theorem original426GatedPrefixCheck25 :
    prefixCheckCovered 11 4 6 6
      NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys archive426GatedBaseAt25 = true := by
  apply prefixCheckCovered_of_feasibility (by decide) (by decide)

  rw [← coverIndexedCheck_eq Light.noBeat12LargeSourceIndex_eq Light.noBeat12LargeTargetIndex_eq]
  exact Light.archive426Gated25AfterRoot

#print axioms original426GatedPrefixAddress25
#print axioms original426GatedPrefixCheck25


end FiniteTopology.R490FloorChecks
