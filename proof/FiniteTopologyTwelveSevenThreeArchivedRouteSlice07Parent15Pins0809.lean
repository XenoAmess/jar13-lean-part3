module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent15_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent15 8).all (fun inserted =>
      (parentRouteKeys slice07Parent15 Slice07Routes).contains
        (candidateKey slice07Parent15 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent15 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent15_pin08_coverage

theorem slice07Parent15_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent15 9).all (fun inserted =>
      (parentRouteKeys slice07Parent15 Slice07Routes).contains
        (candidateKey slice07Parent15 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent15 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent15_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
