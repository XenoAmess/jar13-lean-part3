module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent04_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent04 4).all (fun inserted =>
      (parentRouteKeys slice07Parent04 Slice07Routes).contains
        (candidateKey slice07Parent04 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent04 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent04_pin04_coverage

theorem slice07Parent04_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent04 5).all (fun inserted =>
      (parentRouteKeys slice07Parent04 Slice07Routes).contains
        (candidateKey slice07Parent04 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent04 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent04_pin05_coverage

theorem slice07Parent04_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent04 6).all (fun inserted =>
      (parentRouteKeys slice07Parent04 Slice07Routes).contains
        (candidateKey slice07Parent04 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent04 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent04_pin06_coverage

theorem slice07Parent04_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent04 7).all (fun inserted =>
      (parentRouteKeys slice07Parent04 Slice07Routes).contains
        (candidateKey slice07Parent04 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent04 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent04_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
