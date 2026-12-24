module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent11_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent11 0).all (fun inserted =>
      (parentRouteKeys slice02Parent11 Slice02Routes).contains
        (candidateKey slice02Parent11 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent11 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent11_pin00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
