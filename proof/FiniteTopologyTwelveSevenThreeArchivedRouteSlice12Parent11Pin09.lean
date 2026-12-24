module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent11_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent11 9).all (fun inserted =>
      (parentRouteKeys slice12Parent11 Slice12Routes).contains
        (candidateKey slice12Parent11 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent11 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent11_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
