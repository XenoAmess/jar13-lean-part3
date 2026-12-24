module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent12_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent12 4).all (fun inserted =>
      (parentRouteKeys slice04Parent12 Slice04Routes).contains
        (candidateKey slice04Parent12 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent12 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent12_pin04_coverage

theorem slice04Parent12_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent12 5).all (fun inserted =>
      (parentRouteKeys slice04Parent12 Slice04Routes).contains
        (candidateKey slice04Parent12 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent12 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent12_pin05_coverage

theorem slice04Parent12_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent12 6).all (fun inserted =>
      (parentRouteKeys slice04Parent12 Slice04Routes).contains
        (candidateKey slice04Parent12 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent12 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent12_pin06_coverage

theorem slice04Parent12_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent12 7).all (fun inserted =>
      (parentRouteKeys slice04Parent12 Slice04Routes).contains
        (candidateKey slice04Parent12 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent12 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent12_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
