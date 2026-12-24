module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent03_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent03 8).all (fun inserted =>
      (parentRouteKeys slice11Parent03 Slice11Routes).contains
        (candidateKey slice11Parent03 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent03 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent03_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
