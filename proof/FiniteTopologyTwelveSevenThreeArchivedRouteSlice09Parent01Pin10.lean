module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent01
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent01_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent01 10).all (fun inserted =>
      (parentRouteKeys slice09Parent01 Slice09Routes).contains
        (candidateKey slice09Parent01 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent01 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent01_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
