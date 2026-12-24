module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent13
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent13_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent13 8).all (fun inserted =>
      (parentRouteKeys slice18Parent13 Slice18Routes).contains
        (candidateKey slice18Parent13 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent13 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent13_pin08_coverage

theorem slice18Parent13_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent13 9).all (fun inserted =>
      (parentRouteKeys slice18Parent13 Slice18Routes).contains
        (candidateKey slice18Parent13 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent13 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent13_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
