module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent07_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent07 2).all (fun inserted =>
      (parentRouteKeys slice11Parent07 Slice11Routes).contains
        (candidateKey slice11Parent07 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent07 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent07_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
