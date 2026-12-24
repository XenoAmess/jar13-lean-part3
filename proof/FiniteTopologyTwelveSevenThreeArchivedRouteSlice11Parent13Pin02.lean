module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent13
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent13_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent13 2).all (fun inserted =>
      (parentRouteKeys slice11Parent13 Slice11Routes).contains
        (candidateKey slice11Parent13 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent13 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent13_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
