module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent11_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent11 1).all (fun inserted =>
      (parentRouteKeys slice11Parent11 Slice11Routes).contains
        (candidateKey slice11Parent11 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent11 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent11_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
