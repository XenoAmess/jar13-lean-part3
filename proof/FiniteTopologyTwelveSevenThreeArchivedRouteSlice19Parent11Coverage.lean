module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent11 : Rows := [2032, 2032, 768, 1024, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent11_original_address : Slice19Parents[11]? = some slice19Parent11 := rfl

#print axioms slice19Parent11_original_address

theorem slice19Parent11_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 0).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin00_coverage

theorem slice19Parent11_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 1).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin01_coverage

theorem slice19Parent11_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 2).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin02_coverage

theorem slice19Parent11_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 3).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin03_coverage

theorem slice19Parent11_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 4).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin04_coverage

theorem slice19Parent11_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 5).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin05_coverage

theorem slice19Parent11_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 6).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin06_coverage

theorem slice19Parent11_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 7).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin07_coverage

theorem slice19Parent11_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 8).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin08_coverage

theorem slice19Parent11_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 9).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin09_coverage

theorem slice19Parent11_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent11 10).all (fun inserted =>
      (parentRouteKeys slice19Parent11 Slice19Routes).contains
        (candidateKey slice19Parent11 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent11 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent11_pin10_coverage

theorem slice19Parent11_coverage :
    checkRegrowthRoster [slice19Parent11] Slice19Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice19Parent11 Slice19Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice19Parent11_pin00_coverage, slice19Parent11_pin01_coverage, slice19Parent11_pin02_coverage, slice19Parent11_pin03_coverage, slice19Parent11_pin04_coverage, slice19Parent11_pin05_coverage, slice19Parent11_pin06_coverage, slice19Parent11_pin07_coverage, slice19Parent11_pin08_coverage, slice19Parent11_pin09_coverage, slice19Parent11_pin10_coverage, Bool.true_and]

#print axioms slice19Parent11_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
