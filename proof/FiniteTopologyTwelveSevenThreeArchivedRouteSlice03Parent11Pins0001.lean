module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent11_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent11 0).all (fun inserted =>
      (parentRouteKeys slice03Parent11 Slice03Routes).contains
        (candidateKey slice03Parent11 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent11 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent11_pin00_coverage

theorem slice03Parent11_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent11 1).all (fun inserted =>
      (parentRouteKeys slice03Parent11 Slice03Routes).contains
        (candidateKey slice03Parent11 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent11 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent11_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
