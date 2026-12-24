module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent16_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent16 4).all (fun inserted =>
      (parentRouteKeys slice07Parent16 Slice07Routes).contains
        (candidateKey slice07Parent16 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent16 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent16_pin04_coverage

theorem slice07Parent16_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent16 5).all (fun inserted =>
      (parentRouteKeys slice07Parent16 Slice07Routes).contains
        (candidateKey slice07Parent16 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent16 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent16_pin05_coverage

theorem slice07Parent16_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent16 6).all (fun inserted =>
      (parentRouteKeys slice07Parent16 Slice07Routes).contains
        (candidateKey slice07Parent16 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent16 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent16_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
