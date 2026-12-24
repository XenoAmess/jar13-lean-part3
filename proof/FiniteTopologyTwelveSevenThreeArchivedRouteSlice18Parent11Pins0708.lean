module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent11_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent11 7).all (fun inserted =>
      (parentRouteKeys slice18Parent11 Slice18Routes).contains
        (candidateKey slice18Parent11 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent11 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent11_pin07_coverage

theorem slice18Parent11_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent11 8).all (fun inserted =>
      (parentRouteKeys slice18Parent11 Slice18Routes).contains
        (candidateKey slice18Parent11 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent11 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent11_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
