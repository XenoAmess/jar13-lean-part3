module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent10
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent10_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent10 0).all (fun inserted =>
      (parentRouteKeys slice03Parent10 Slice03Routes).contains
        (candidateKey slice03Parent10 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent10 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent10_pin00_coverage

theorem slice03Parent10_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent10 1).all (fun inserted =>
      (parentRouteKeys slice03Parent10 Slice03Routes).contains
        (candidateKey slice03Parent10 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent10 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent10_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
