module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent10
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent10_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent10 7).all (fun inserted =>
      (parentRouteKeys slice18Parent10 Slice18Routes).contains
        (candidateKey slice18Parent10 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent10 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent10_pin07_coverage

theorem slice18Parent10_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent10 8).all (fun inserted =>
      (parentRouteKeys slice18Parent10 Slice18Routes).contains
        (candidateKey slice18Parent10 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent10 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent10_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
