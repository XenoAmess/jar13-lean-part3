module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent18
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent18_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent18 9).all (fun inserted =>
      (parentRouteKeys slice07Parent18 Slice07Routes).contains
        (candidateKey slice07Parent18 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent18 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent18_pin09_coverage

theorem slice07Parent18_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent18 10).all (fun inserted =>
      (parentRouteKeys slice07Parent18 Slice07Routes).contains
        (candidateKey slice07Parent18 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent18 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent18_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
