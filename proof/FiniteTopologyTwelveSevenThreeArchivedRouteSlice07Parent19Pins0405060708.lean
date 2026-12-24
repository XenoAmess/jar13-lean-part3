module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent19_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent19 4).all (fun inserted =>
      (parentRouteKeys slice07Parent19 Slice07Routes).contains
        (candidateKey slice07Parent19 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent19 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent19_pin04_coverage

theorem slice07Parent19_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent19 5).all (fun inserted =>
      (parentRouteKeys slice07Parent19 Slice07Routes).contains
        (candidateKey slice07Parent19 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent19 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent19_pin05_coverage

theorem slice07Parent19_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent19 6).all (fun inserted =>
      (parentRouteKeys slice07Parent19 Slice07Routes).contains
        (candidateKey slice07Parent19 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent19 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent19_pin06_coverage

theorem slice07Parent19_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent19 7).all (fun inserted =>
      (parentRouteKeys slice07Parent19 Slice07Routes).contains
        (candidateKey slice07Parent19 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent19 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent19_pin07_coverage

theorem slice07Parent19_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent19 8).all (fun inserted =>
      (parentRouteKeys slice07Parent19 Slice07Routes).contains
        (candidateKey slice07Parent19 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent19 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent19_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
