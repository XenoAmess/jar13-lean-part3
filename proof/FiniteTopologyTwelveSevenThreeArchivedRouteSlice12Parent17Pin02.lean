module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent17
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent17_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent17 2).all (fun inserted =>
      (parentRouteKeys slice12Parent17 Slice12Routes).contains
        (candidateKey slice12Parent17 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent17 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent17_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
