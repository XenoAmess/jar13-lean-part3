module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent11_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent11 8).all (fun inserted =>
      (parentRouteKeys slice07Parent11 Slice07Routes).contains
        (candidateKey slice07Parent11 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent11 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent11_pin08_coverage

theorem slice07Parent11_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent11 9).all (fun inserted =>
      (parentRouteKeys slice07Parent11 Slice07Routes).contains
        (candidateKey slice07Parent11 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent11 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent11_pin09_coverage

theorem slice07Parent11_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent11 10).all (fun inserted =>
      (parentRouteKeys slice07Parent11 Slice07Routes).contains
        (candidateKey slice07Parent11 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent11 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent11_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
