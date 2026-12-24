module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent16_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent16 7).all (fun inserted =>
      (parentRouteKeys slice07Parent16 Slice07Routes).contains
        (candidateKey slice07Parent16 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent16 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent16_pin07_coverage

theorem slice07Parent16_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent16 8).all (fun inserted =>
      (parentRouteKeys slice07Parent16 Slice07Routes).contains
        (candidateKey slice07Parent16 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent16 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent16_pin08_coverage

theorem slice07Parent16_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent16 9).all (fun inserted =>
      (parentRouteKeys slice07Parent16 Slice07Routes).contains
        (candidateKey slice07Parent16 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent16 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent16_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
