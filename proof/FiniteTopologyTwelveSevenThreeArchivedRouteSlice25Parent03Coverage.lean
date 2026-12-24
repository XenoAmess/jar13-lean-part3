module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice25
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice25Parent03 : Rows := [2040, 2032, 1024, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice25Parent03_original_address : Slice25Parents[3]? = some slice25Parent03 := rfl

#print axioms slice25Parent03_original_address

theorem slice25Parent03_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 0).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin00_coverage

theorem slice25Parent03_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 1).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin01_coverage

theorem slice25Parent03_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 2).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin02_coverage

theorem slice25Parent03_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 3).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin03_coverage

theorem slice25Parent03_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 4).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin04_coverage

theorem slice25Parent03_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 5).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin05_coverage

theorem slice25Parent03_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 6).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin06_coverage

theorem slice25Parent03_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 7).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin07_coverage

theorem slice25Parent03_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 8).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin08_coverage

theorem slice25Parent03_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 9).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin09_coverage

theorem slice25Parent03_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent03 10).all (fun inserted =>
      (parentRouteKeys slice25Parent03 Slice25Routes).contains
        (candidateKey slice25Parent03 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent03 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent03_pin10_coverage

theorem slice25Parent03_coverage :
    checkRegrowthRoster [slice25Parent03] Slice25Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice25Parent03 Slice25Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice25Parent03_pin00_coverage, slice25Parent03_pin01_coverage, slice25Parent03_pin02_coverage, slice25Parent03_pin03_coverage, slice25Parent03_pin04_coverage, slice25Parent03_pin05_coverage, slice25Parent03_pin06_coverage, slice25Parent03_pin07_coverage, slice25Parent03_pin08_coverage, slice25Parent03_pin09_coverage, slice25Parent03_pin10_coverage, Bool.true_and]

#print axioms slice25Parent03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
