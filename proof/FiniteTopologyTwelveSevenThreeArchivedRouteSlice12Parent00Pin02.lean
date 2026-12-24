module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent00_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent00 2).all (fun inserted =>
      (parentRouteKeys slice12Parent00 Slice12Routes).contains
        (candidateKey slice12Parent00 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent00 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent00_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
