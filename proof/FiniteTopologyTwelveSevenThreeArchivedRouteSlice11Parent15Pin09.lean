module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent15_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent15 9).all (fun inserted =>
      (parentRouteKeys slice11Parent15 Slice11Routes).contains
        (candidateKey slice11Parent15 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent15 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent15_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
