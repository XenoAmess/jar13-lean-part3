module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent06_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent06 0).all (fun inserted =>
      (parentRouteKeys slice02Parent06 Slice02Routes).contains
        (candidateKey slice02Parent06 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent06 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent06_pin00_coverage

theorem slice02Parent06_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent06 1).all (fun inserted =>
      (parentRouteKeys slice02Parent06 Slice02Routes).contains
        (candidateKey slice02Parent06 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent06 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent06_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
