module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent06_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent06 10).all (fun inserted =>
      (parentRouteKeys slice12Parent06 Slice12Routes).contains
        (candidateKey slice12Parent06 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent06 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent06_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
