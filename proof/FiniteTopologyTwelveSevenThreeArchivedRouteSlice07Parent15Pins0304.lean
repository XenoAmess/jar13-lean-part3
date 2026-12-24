module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent15_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent15 3).all (fun inserted =>
      (parentRouteKeys slice07Parent15 Slice07Routes).contains
        (candidateKey slice07Parent15 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent15 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent15_pin03_coverage

theorem slice07Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent15 4).all (fun inserted =>
      (parentRouteKeys slice07Parent15 Slice07Routes).contains
        (candidateKey slice07Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent15_pin04_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
