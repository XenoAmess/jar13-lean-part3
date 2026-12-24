module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent04_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent04 3).all (fun inserted =>
      (parentRouteKeys slice09Parent04 Slice09Routes).contains
        (candidateKey slice09Parent04 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent04 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent04_pin03_coverage

theorem slice09Parent04_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent04 4).all (fun inserted =>
      (parentRouteKeys slice09Parent04 Slice09Routes).contains
        (candidateKey slice09Parent04 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent04 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent04_pin04_coverage

theorem slice09Parent04_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent04 5).all (fun inserted =>
      (parentRouteKeys slice09Parent04 Slice09Routes).contains
        (candidateKey slice09Parent04 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent04 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent04_pin05_coverage

theorem slice09Parent04_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent04 6).all (fun inserted =>
      (parentRouteKeys slice09Parent04 Slice09Routes).contains
        (candidateKey slice09Parent04 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent04 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent04_pin06_coverage

theorem slice09Parent04_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent04 7).all (fun inserted =>
      (parentRouteKeys slice09Parent04 Slice09Routes).contains
        (candidateKey slice09Parent04 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent04 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent04_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
