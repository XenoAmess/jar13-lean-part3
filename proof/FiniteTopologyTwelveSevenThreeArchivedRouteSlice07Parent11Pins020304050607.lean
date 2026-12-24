module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent11_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent11 2).all (fun inserted =>
      (parentRouteKeys slice07Parent11 Slice07Routes).contains
        (candidateKey slice07Parent11 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent11 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent11_pin02_coverage

theorem slice07Parent11_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent11 3).all (fun inserted =>
      (parentRouteKeys slice07Parent11 Slice07Routes).contains
        (candidateKey slice07Parent11 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent11 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent11_pin03_coverage

theorem slice07Parent11_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent11 4).all (fun inserted =>
      (parentRouteKeys slice07Parent11 Slice07Routes).contains
        (candidateKey slice07Parent11 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent11 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent11_pin04_coverage

theorem slice07Parent11_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent11 5).all (fun inserted =>
      (parentRouteKeys slice07Parent11 Slice07Routes).contains
        (candidateKey slice07Parent11 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent11 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent11_pin05_coverage

theorem slice07Parent11_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent11 6).all (fun inserted =>
      (parentRouteKeys slice07Parent11 Slice07Routes).contains
        (candidateKey slice07Parent11 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent11 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent11_pin06_coverage

theorem slice07Parent11_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent11 7).all (fun inserted =>
      (parentRouteKeys slice07Parent11 Slice07Routes).contains
        (candidateKey slice07Parent11 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent11 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent11_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
