module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent16_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent16 3).all (fun inserted =>
      (parentRouteKeys slice18Parent16 Slice18Routes).contains
        (candidateKey slice18Parent16 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent16 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent16_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
