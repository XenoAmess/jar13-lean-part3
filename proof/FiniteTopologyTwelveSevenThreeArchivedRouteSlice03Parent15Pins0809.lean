module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent15_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent15 8).all (fun inserted =>
      (parentRouteKeys slice03Parent15 Slice03Routes).contains
        (candidateKey slice03Parent15 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent15 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent15_pin08_coverage

theorem slice03Parent15_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent15 9).all (fun inserted =>
      (parentRouteKeys slice03Parent15 Slice03Routes).contains
        (candidateKey slice03Parent15 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent15 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent15_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
