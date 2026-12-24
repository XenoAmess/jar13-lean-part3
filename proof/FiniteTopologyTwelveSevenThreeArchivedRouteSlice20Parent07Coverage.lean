module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice20
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice20Parent07 : Rows := [2032, 2032, 1536, 1024, 0, 0, 0, 0, 0, 0, 0]

theorem slice20Parent07_original_address : Slice20Parents[7]? = some slice20Parent07 := rfl

#print axioms slice20Parent07_original_address

theorem slice20Parent07_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 0).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin00_coverage

theorem slice20Parent07_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 1).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin01_coverage

theorem slice20Parent07_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 2).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin02_coverage

theorem slice20Parent07_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 3).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin03_coverage

theorem slice20Parent07_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 4).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin04_coverage

theorem slice20Parent07_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 5).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin05_coverage

theorem slice20Parent07_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 6).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin06_coverage

theorem slice20Parent07_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 7).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin07_coverage

theorem slice20Parent07_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 8).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin08_coverage

theorem slice20Parent07_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 9).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin09_coverage

theorem slice20Parent07_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent07 10).all (fun inserted =>
      (parentRouteKeys slice20Parent07 Slice20Routes).contains
        (candidateKey slice20Parent07 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent07 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent07_pin10_coverage

theorem slice20Parent07_coverage :
    checkRegrowthRoster [slice20Parent07] Slice20Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice20Parent07 Slice20Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice20Parent07_pin00_coverage, slice20Parent07_pin01_coverage, slice20Parent07_pin02_coverage, slice20Parent07_pin03_coverage, slice20Parent07_pin04_coverage, slice20Parent07_pin05_coverage, slice20Parent07_pin06_coverage, slice20Parent07_pin07_coverage, slice20Parent07_pin08_coverage, slice20Parent07_pin09_coverage, slice20Parent07_pin10_coverage, Bool.true_and]

#print axioms slice20Parent07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
