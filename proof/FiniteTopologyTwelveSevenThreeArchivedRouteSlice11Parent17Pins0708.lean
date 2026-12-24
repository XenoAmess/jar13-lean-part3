module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent17
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent17_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent17 7).all (fun inserted =>
      (parentRouteKeys slice11Parent17 Slice11Routes).contains
        (candidateKey slice11Parent17 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent17 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent17_pin07_coverage

theorem slice11Parent17_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent17 8).all (fun inserted =>
      (parentRouteKeys slice11Parent17 Slice11Routes).contains
        (candidateKey slice11Parent17 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent17 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent17_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
