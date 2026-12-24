module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent11_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent11 3).all (fun inserted =>
      (parentRouteKeys slice03Parent11 Slice03Routes).contains
        (candidateKey slice03Parent11 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent11 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent11_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
