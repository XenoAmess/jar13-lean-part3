module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent10
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent10_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent10 1).all (fun inserted =>
      (parentRouteKeys slice14Parent10 Slice14Routes).contains
        (candidateKey slice14Parent10 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent10 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent10_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
