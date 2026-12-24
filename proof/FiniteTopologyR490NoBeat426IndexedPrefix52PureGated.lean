module

public import FiniteTopologyR490NoBeat426IndexedPrefix52PureGatedJoinBlock9
public import FiniteTopologyR490NoBeatCoverLightIndexSound

@[expose] public section

namespace FiniteTopology.R490FloorChecks

set_option maxRecDepth 25000
set_option maxHeartbeats 0


open CoverGate WeakDeletionLevelLayouts

def archive426GatedBaseAt52 : List Nat := [0, 0, 0, 0, 7, 15]

theorem original426GatedPrefixAddress52 :
    (((prefixes 4 2).toArray.extract 43 61)[9]?) =
      some archive426GatedBaseAt52 := by
  decide +kernel

theorem original426GatedPrefixCheck52 :
    prefixCheckCovered 11 4 6 6
      NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys archive426GatedBaseAt52 = true := by
  apply prefixCheckCovered_of_feasibility (by decide) (by decide)

  rw [← coverIndexedCheck_eq Light.noBeat12LargeSourceIndex_eq Light.noBeat12LargeTargetIndex_eq]
  exact Light.archive426Gated52AfterRoot

#print axioms original426GatedPrefixAddress52
#print axioms original426GatedPrefixCheck52


end FiniteTopology.R490FloorChecks
