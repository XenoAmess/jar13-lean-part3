module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent05_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent05 10).all (fun inserted =>
      (parentRouteKeys slice11Parent05 Slice11Routes).contains
        (candidateKey slice11Parent05 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent05 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent05_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
