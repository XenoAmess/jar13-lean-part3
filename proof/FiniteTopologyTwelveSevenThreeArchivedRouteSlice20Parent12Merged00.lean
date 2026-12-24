module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice20
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice20Parent12 : Rows := [2032, 2032, 1664, 1792, 0, 0, 0, 0, 0, 0, 0]

theorem slice20Parent12_original_address : Slice20Parents[12]? = some slice20Parent12 := rfl

#print axioms slice20Parent12_original_address

theorem slice20Parent12_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent12 0).all (fun inserted =>
      (parentRouteKeys slice20Parent12 Slice20Routes).contains
        (candidateKey slice20Parent12 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent12 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent12_pin00_coverage

theorem slice20Parent12_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent12 1).all (fun inserted =>
      (parentRouteKeys slice20Parent12 Slice20Routes).contains
        (candidateKey slice20Parent12 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent12 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent12_pin01_coverage

theorem slice20Parent12_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent12 2).all (fun inserted =>
      (parentRouteKeys slice20Parent12 Slice20Routes).contains
        (candidateKey slice20Parent12 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent12 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent12_pin02_coverage

theorem slice20Parent12_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent12 3).all (fun inserted =>
      (parentRouteKeys slice20Parent12 Slice20Routes).contains
        (candidateKey slice20Parent12 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent12 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent12_pin03_coverage

theorem slice20Parent12_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent12 4).all (fun inserted =>
      (parentRouteKeys slice20Parent12 Slice20Routes).contains
        (candidateKey slice20Parent12 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent12 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent12_pin04_coverage

theorem slice20Parent12_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent12 5).all (fun inserted =>
      (parentRouteKeys slice20Parent12 Slice20Routes).contains
        (candidateKey slice20Parent12 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent12 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent12_pin05_coverage

theorem slice20Parent12_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent12 6).all (fun inserted =>
      (parentRouteKeys slice20Parent12 Slice20Routes).contains
        (candidateKey slice20Parent12 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent12 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent12_pin06_coverage

theorem slice20Parent12_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent12 7).all (fun inserted =>
      (parentRouteKeys slice20Parent12 Slice20Routes).contains
        (candidateKey slice20Parent12 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent12 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent12_pin07_coverage

theorem slice20Parent12_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent12 8).all (fun inserted =>
      (parentRouteKeys slice20Parent12 Slice20Routes).contains
        (candidateKey slice20Parent12 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent12 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent12_pin08_coverage

theorem slice20Parent12_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent12 9).all (fun inserted =>
      (parentRouteKeys slice20Parent12 Slice20Routes).contains
        (candidateKey slice20Parent12 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent12 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent12_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
