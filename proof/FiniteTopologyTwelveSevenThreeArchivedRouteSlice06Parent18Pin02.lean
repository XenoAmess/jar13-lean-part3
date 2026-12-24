module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent18
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent18_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent18 2).all (fun inserted =>
      (parentRouteKeys slice06Parent18 Slice06Routes).contains
        (candidateKey slice06Parent18 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent18 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent18_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
