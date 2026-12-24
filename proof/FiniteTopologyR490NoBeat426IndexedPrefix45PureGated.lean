module

public import FiniteTopologyR490NoBeat426IndexedPrefix45PureGatedJoinBlock10
public import FiniteTopologyR490NoBeatCoverLightIndexSound

@[expose] public section

namespace FiniteTopology.R490FloorChecks

set_option maxRecDepth 25000
set_option maxHeartbeats 0


open CoverGate WeakDeletionLevelLayouts

def archive426GatedBaseAt45 : List Nat := [0, 0, 0, 0, 7, 7]

theorem original426GatedPrefixAddress45 :
    (((prefixes 4 2).toArray.extract 43 61)[2]?) =
      some archive426GatedBaseAt45 := by
  decide +kernel

theorem original426GatedPrefixCheck45 :
    prefixCheckCovered 11 4 6 6
      NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys archive426GatedBaseAt45 = true := by
  apply prefixCheckCovered_of_feasibility (by decide) (by decide)

  rw [← coverIndexedCheck_eq Light.noBeat12LargeSourceIndex_eq Light.noBeat12LargeTargetIndex_eq]
  exact Light.archive426Gated45AfterRoot

#print axioms original426GatedPrefixAddress45
#print axioms original426GatedPrefixCheck45


end FiniteTopology.R490FloorChecks
