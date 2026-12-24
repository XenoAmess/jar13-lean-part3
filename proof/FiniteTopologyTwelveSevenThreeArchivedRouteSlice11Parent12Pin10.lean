module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent12_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent12 10).all (fun inserted =>
      (parentRouteKeys slice11Parent12 Slice11Routes).contains
        (candidateKey slice11Parent12 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent12 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent12_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
