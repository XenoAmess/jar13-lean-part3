module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice20
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice20Parent09 : Rows := [2032, 2032, 1536, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice20Parent09_original_address : Slice20Parents[9]? = some slice20Parent09 := rfl

#print axioms slice20Parent09_original_address

theorem slice20Parent09_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent09 0).all (fun inserted =>
      (parentRouteKeys slice20Parent09 Slice20Routes).contains
        (candidateKey slice20Parent09 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent09 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent09_pin00_coverage

theorem slice20Parent09_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent09 1).all (fun inserted =>
      (parentRouteKeys slice20Parent09 Slice20Routes).contains
        (candidateKey slice20Parent09 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent09 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent09_pin01_coverage

theorem slice20Parent09_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent09 2).all (fun inserted =>
      (parentRouteKeys slice20Parent09 Slice20Routes).contains
        (candidateKey slice20Parent09 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent09 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent09_pin02_coverage

theorem slice20Parent09_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent09 3).all (fun inserted =>
      (parentRouteKeys slice20Parent09 Slice20Routes).contains
        (candidateKey slice20Parent09 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent09 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent09_pin03_coverage

theorem slice20Parent09_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent09 4).all (fun inserted =>
      (parentRouteKeys slice20Parent09 Slice20Routes).contains
        (candidateKey slice20Parent09 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent09 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent09_pin04_coverage

theorem slice20Parent09_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent09 5).all (fun inserted =>
      (parentRouteKeys slice20Parent09 Slice20Routes).contains
        (candidateKey slice20Parent09 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent09 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent09_pin05_coverage

theorem slice20Parent09_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent09 6).all (fun inserted =>
      (parentRouteKeys slice20Parent09 Slice20Routes).contains
        (candidateKey slice20Parent09 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent09 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent09_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
