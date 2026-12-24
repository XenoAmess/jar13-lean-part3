module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent11_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent11 3).all (fun inserted =>
      (parentRouteKeys slice04Parent11 Slice04Routes).contains
        (candidateKey slice04Parent11 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent11 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent11_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
