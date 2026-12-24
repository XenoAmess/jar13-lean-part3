module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent02
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent02_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent02 3).all (fun inserted =>
      (parentRouteKeys slice04Parent02 Slice04Routes).contains
        (candidateKey slice04Parent02 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent02 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent02_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
