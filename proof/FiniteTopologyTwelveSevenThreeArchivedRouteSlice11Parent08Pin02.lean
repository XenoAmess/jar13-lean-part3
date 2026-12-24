module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent08_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent08 2).all (fun inserted =>
      (parentRouteKeys slice11Parent08 Slice11Routes).contains
        (candidateKey slice11Parent08 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent08 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent08_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
