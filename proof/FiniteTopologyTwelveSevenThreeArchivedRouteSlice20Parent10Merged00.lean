module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice20
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice20Parent10 : Rows := [2032, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0]

theorem slice20Parent10_original_address : Slice20Parents[10]? = some slice20Parent10 := rfl

#print axioms slice20Parent10_original_address

theorem slice20Parent10_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent10 0).all (fun inserted =>
      (parentRouteKeys slice20Parent10 Slice20Routes).contains
        (candidateKey slice20Parent10 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent10 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent10_pin00_coverage

theorem slice20Parent10_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent10 1).all (fun inserted =>
      (parentRouteKeys slice20Parent10 Slice20Routes).contains
        (candidateKey slice20Parent10 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent10 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent10_pin01_coverage

theorem slice20Parent10_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent10 2).all (fun inserted =>
      (parentRouteKeys slice20Parent10 Slice20Routes).contains
        (candidateKey slice20Parent10 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent10 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent10_pin02_coverage

theorem slice20Parent10_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent10 3).all (fun inserted =>
      (parentRouteKeys slice20Parent10 Slice20Routes).contains
        (candidateKey slice20Parent10 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent10 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent10_pin03_coverage

theorem slice20Parent10_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent10 4).all (fun inserted =>
      (parentRouteKeys slice20Parent10 Slice20Routes).contains
        (candidateKey slice20Parent10 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent10 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent10_pin04_coverage

theorem slice20Parent10_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent10 5).all (fun inserted =>
      (parentRouteKeys slice20Parent10 Slice20Routes).contains
        (candidateKey slice20Parent10 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent10 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent10_pin05_coverage

theorem slice20Parent10_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent10 6).all (fun inserted =>
      (parentRouteKeys slice20Parent10 Slice20Routes).contains
        (candidateKey slice20Parent10 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent10 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent10_pin06_coverage

theorem slice20Parent10_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent10 7).all (fun inserted =>
      (parentRouteKeys slice20Parent10 Slice20Routes).contains
        (candidateKey slice20Parent10 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent10 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent10_pin07_coverage

theorem slice20Parent10_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent10 8).all (fun inserted =>
      (parentRouteKeys slice20Parent10 Slice20Routes).contains
        (candidateKey slice20Parent10 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent10 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent10_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
