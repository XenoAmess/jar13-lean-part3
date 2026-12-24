module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice20
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice20Parent02 : Rows := [2032, 2032, 1280, 1536, 0, 0, 0, 0, 0, 0, 0]

theorem slice20Parent02_original_address : Slice20Parents[2]? = some slice20Parent02 := rfl

#print axioms slice20Parent02_original_address

theorem slice20Parent02_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 0).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin00_coverage

theorem slice20Parent02_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 1).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin01_coverage

theorem slice20Parent02_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 2).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin02_coverage

theorem slice20Parent02_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 3).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin03_coverage

theorem slice20Parent02_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 4).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin04_coverage

theorem slice20Parent02_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 5).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin05_coverage

theorem slice20Parent02_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 6).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin06_coverage

theorem slice20Parent02_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 7).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin07_coverage

theorem slice20Parent02_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 8).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin08_coverage

theorem slice20Parent02_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 9).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin09_coverage

theorem slice20Parent02_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent02 10).all (fun inserted =>
      (parentRouteKeys slice20Parent02 Slice20Routes).contains
        (candidateKey slice20Parent02 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent02 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent02_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
