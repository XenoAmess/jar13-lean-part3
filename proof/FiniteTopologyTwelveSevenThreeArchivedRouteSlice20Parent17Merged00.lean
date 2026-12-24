module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice20
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice20Parent17 : Rows := [2032, 2032, 1792, 1536, 0, 0, 0, 0, 0, 0, 0]

theorem slice20Parent17_original_address : Slice20Parents[17]? = some slice20Parent17 := rfl

#print axioms slice20Parent17_original_address

theorem slice20Parent17_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 0).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin00_coverage

theorem slice20Parent17_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 1).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin01_coverage

theorem slice20Parent17_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 2).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin02_coverage

theorem slice20Parent17_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 3).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin03_coverage

theorem slice20Parent17_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 4).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin04_coverage

theorem slice20Parent17_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 5).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin05_coverage

theorem slice20Parent17_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 6).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin06_coverage

theorem slice20Parent17_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 7).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin07_coverage

theorem slice20Parent17_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 8).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin08_coverage

theorem slice20Parent17_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 9).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin09_coverage

theorem slice20Parent17_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent17 10).all (fun inserted =>
      (parentRouteKeys slice20Parent17 Slice20Routes).contains
        (candidateKey slice20Parent17 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent17 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent17_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
