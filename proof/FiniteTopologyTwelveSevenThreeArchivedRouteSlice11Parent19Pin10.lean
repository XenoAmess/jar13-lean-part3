module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent19_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent19 10).all (fun inserted =>
      (parentRouteKeys slice11Parent19 Slice11Routes).contains
        (candidateKey slice11Parent19 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent19 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent19_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
