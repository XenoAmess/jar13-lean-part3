module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice24
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice24Parent16 : Rows := [2040, 1016, 1024, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice24Parent16_original_address : Slice24Parents[16]? = some slice24Parent16 := rfl

#print axioms slice24Parent16_original_address

theorem slice24Parent16_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 0).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin00_coverage

theorem slice24Parent16_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 1).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin01_coverage

theorem slice24Parent16_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 2).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin02_coverage

theorem slice24Parent16_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 3).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin03_coverage

theorem slice24Parent16_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 4).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin04_coverage

theorem slice24Parent16_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 5).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin05_coverage

theorem slice24Parent16_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 6).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin06_coverage

theorem slice24Parent16_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 7).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin07_coverage

theorem slice24Parent16_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 8).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin08_coverage

theorem slice24Parent16_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 9).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin09_coverage

theorem slice24Parent16_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent16 10).all (fun inserted =>
      (parentRouteKeys slice24Parent16 Slice24Routes).contains
        (candidateKey slice24Parent16 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent16 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent16_pin10_coverage

theorem slice24Parent16_coverage :
    checkRegrowthRoster [slice24Parent16] Slice24Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice24Parent16 Slice24Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice24Parent16_pin00_coverage, slice24Parent16_pin01_coverage, slice24Parent16_pin02_coverage, slice24Parent16_pin03_coverage, slice24Parent16_pin04_coverage, slice24Parent16_pin05_coverage, slice24Parent16_pin06_coverage, slice24Parent16_pin07_coverage, slice24Parent16_pin08_coverage, slice24Parent16_pin09_coverage, slice24Parent16_pin10_coverage, Bool.true_and]

#print axioms slice24Parent16_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
