module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent18
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent18_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent18 8).all (fun inserted =>
      (parentRouteKeys slice03Parent18 Slice03Routes).contains
        (candidateKey slice03Parent18 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent18 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent18_pin08_coverage

theorem slice03Parent18_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent18 9).all (fun inserted =>
      (parentRouteKeys slice03Parent18 Slice03Routes).contains
        (candidateKey slice03Parent18 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent18 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent18_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
