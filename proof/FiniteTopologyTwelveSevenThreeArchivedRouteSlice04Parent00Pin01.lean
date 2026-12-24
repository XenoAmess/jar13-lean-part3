module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent00_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent00 1).all (fun inserted =>
      (parentRouteKeys slice04Parent00 Slice04Routes).contains
        (candidateKey slice04Parent00 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent00 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent00_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
