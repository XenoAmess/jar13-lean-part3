module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent01
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent01_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent01 4).all (fun inserted =>
      (parentRouteKeys slice02Parent01 Slice02Routes).contains
        (candidateKey slice02Parent01 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent01 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent01_pin04_coverage

theorem slice02Parent01_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent01 5).all (fun inserted =>
      (parentRouteKeys slice02Parent01 Slice02Routes).contains
        (candidateKey slice02Parent01 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent01 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent01_pin05_coverage

theorem slice02Parent01_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent01 6).all (fun inserted =>
      (parentRouteKeys slice02Parent01 Slice02Routes).contains
        (candidateKey slice02Parent01 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent01 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent01_pin06_coverage

theorem slice02Parent01_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent01 7).all (fun inserted =>
      (parentRouteKeys slice02Parent01 Slice02Routes).contains
        (candidateKey slice02Parent01 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent01 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent01_pin07_coverage

theorem slice02Parent01_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent01 8).all (fun inserted =>
      (parentRouteKeys slice02Parent01 Slice02Routes).contains
        (candidateKey slice02Parent01 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent01 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent01_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
