module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent11_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent11 2).all (fun inserted =>
      (parentRouteKeys slice10Parent11 Slice10Routes).contains
        (candidateKey slice10Parent11 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent11 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent11_pin02_coverage

theorem slice10Parent11_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent11 3).all (fun inserted =>
      (parentRouteKeys slice10Parent11 Slice10Routes).contains
        (candidateKey slice10Parent11 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent11 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent11_pin03_coverage

theorem slice10Parent11_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent11 4).all (fun inserted =>
      (parentRouteKeys slice10Parent11 Slice10Routes).contains
        (candidateKey slice10Parent11 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent11 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent11_pin04_coverage

theorem slice10Parent11_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent11 5).all (fun inserted =>
      (parentRouteKeys slice10Parent11 Slice10Routes).contains
        (candidateKey slice10Parent11 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent11 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent11_pin05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
