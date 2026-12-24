module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice20
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice20Parent19 : Rows := [2032, 2032, 1792, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice20Parent19_original_address : Slice20Parents[19]? = some slice20Parent19 := rfl

#print axioms slice20Parent19_original_address

theorem slice20Parent19_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent19 0).all (fun inserted =>
      (parentRouteKeys slice20Parent19 Slice20Routes).contains
        (candidateKey slice20Parent19 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent19 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent19_pin00_coverage

theorem slice20Parent19_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent19 1).all (fun inserted =>
      (parentRouteKeys slice20Parent19 Slice20Routes).contains
        (candidateKey slice20Parent19 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent19 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent19_pin01_coverage

theorem slice20Parent19_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent19 2).all (fun inserted =>
      (parentRouteKeys slice20Parent19 Slice20Routes).contains
        (candidateKey slice20Parent19 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent19 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent19_pin02_coverage

theorem slice20Parent19_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent19 3).all (fun inserted =>
      (parentRouteKeys slice20Parent19 Slice20Routes).contains
        (candidateKey slice20Parent19 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent19 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent19_pin03_coverage

theorem slice20Parent19_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent19 4).all (fun inserted =>
      (parentRouteKeys slice20Parent19 Slice20Routes).contains
        (candidateKey slice20Parent19 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent19 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent19_pin04_coverage

theorem slice20Parent19_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent19 5).all (fun inserted =>
      (parentRouteKeys slice20Parent19 Slice20Routes).contains
        (candidateKey slice20Parent19 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent19 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent19_pin05_coverage

theorem slice20Parent19_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent19 6).all (fun inserted =>
      (parentRouteKeys slice20Parent19 Slice20Routes).contains
        (candidateKey slice20Parent19 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent19 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent19_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
