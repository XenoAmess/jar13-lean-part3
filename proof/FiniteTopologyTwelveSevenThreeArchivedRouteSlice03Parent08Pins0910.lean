module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent08_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent08 9).all (fun inserted =>
      (parentRouteKeys slice03Parent08 Slice03Routes).contains
        (candidateKey slice03Parent08 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent08 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent08_pin09_coverage

theorem slice03Parent08_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent08 10).all (fun inserted =>
      (parentRouteKeys slice03Parent08 Slice03Routes).contains
        (candidateKey slice03Parent08 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent08 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent08_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
