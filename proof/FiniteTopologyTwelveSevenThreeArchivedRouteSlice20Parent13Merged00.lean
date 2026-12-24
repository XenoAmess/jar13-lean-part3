module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice20
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice20Parent13 : Rows := [2032, 2032, 1728, 1792, 0, 0, 0, 0, 0, 0, 0]

theorem slice20Parent13_original_address : Slice20Parents[13]? = some slice20Parent13 := rfl

#print axioms slice20Parent13_original_address

theorem slice20Parent13_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent13 0).all (fun inserted =>
      (parentRouteKeys slice20Parent13 Slice20Routes).contains
        (candidateKey slice20Parent13 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent13 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent13_pin00_coverage

theorem slice20Parent13_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent13 1).all (fun inserted =>
      (parentRouteKeys slice20Parent13 Slice20Routes).contains
        (candidateKey slice20Parent13 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent13 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent13_pin01_coverage

theorem slice20Parent13_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent13 2).all (fun inserted =>
      (parentRouteKeys slice20Parent13 Slice20Routes).contains
        (candidateKey slice20Parent13 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent13 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent13_pin02_coverage

theorem slice20Parent13_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent13 3).all (fun inserted =>
      (parentRouteKeys slice20Parent13 Slice20Routes).contains
        (candidateKey slice20Parent13 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent13 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent13_pin03_coverage

theorem slice20Parent13_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent13 4).all (fun inserted =>
      (parentRouteKeys slice20Parent13 Slice20Routes).contains
        (candidateKey slice20Parent13 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent13 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent13_pin04_coverage

theorem slice20Parent13_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent13 5).all (fun inserted =>
      (parentRouteKeys slice20Parent13 Slice20Routes).contains
        (candidateKey slice20Parent13 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent13 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent13_pin05_coverage

theorem slice20Parent13_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent13 6).all (fun inserted =>
      (parentRouteKeys slice20Parent13 Slice20Routes).contains
        (candidateKey slice20Parent13 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent13 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent13_pin06_coverage

theorem slice20Parent13_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent13 7).all (fun inserted =>
      (parentRouteKeys slice20Parent13 Slice20Routes).contains
        (candidateKey slice20Parent13 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent13 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent13_pin07_coverage

theorem slice20Parent13_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent13 8).all (fun inserted =>
      (parentRouteKeys slice20Parent13 Slice20Routes).contains
        (candidateKey slice20Parent13 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent13 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent13_pin08_coverage

theorem slice20Parent13_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent13 9).all (fun inserted =>
      (parentRouteKeys slice20Parent13 Slice20Routes).contains
        (candidateKey slice20Parent13 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent13 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent13_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
