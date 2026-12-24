module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent19_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent19 2).all (fun inserted =>
      (parentRouteKeys slice18Parent19 Slice18Routes).contains
        (candidateKey slice18Parent19 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent19 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent19_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
