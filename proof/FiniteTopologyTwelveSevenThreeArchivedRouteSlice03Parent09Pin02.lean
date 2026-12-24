module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent09
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent09_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent09 2).all (fun inserted =>
      (parentRouteKeys slice03Parent09 Slice03Routes).contains
        (candidateKey slice03Parent09 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent09 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent09_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
