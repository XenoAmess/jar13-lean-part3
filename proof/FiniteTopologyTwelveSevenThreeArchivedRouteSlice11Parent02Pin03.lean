module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent02
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent02_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent02 3).all (fun inserted =>
      (parentRouteKeys slice11Parent02 Slice11Routes).contains
        (candidateKey slice11Parent02 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent02 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent02_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
