module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice21Parent17Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice21Parent17_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent17 6).all (fun inserted =>
      (parentRouteKeys slice21Parent17 Slice21Routes).contains
        (candidateKey slice21Parent17 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent17 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent17_pin06_coverage

theorem slice21Parent17_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent17 7).all (fun inserted =>
      (parentRouteKeys slice21Parent17 Slice21Routes).contains
        (candidateKey slice21Parent17 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent17 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent17_pin07_coverage

theorem slice21Parent17_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent17 8).all (fun inserted =>
      (parentRouteKeys slice21Parent17 Slice21Routes).contains
        (candidateKey slice21Parent17 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent17 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent17_pin08_coverage

theorem slice21Parent17_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent17 9).all (fun inserted =>
      (parentRouteKeys slice21Parent17 Slice21Routes).contains
        (candidateKey slice21Parent17 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent17 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent17_pin09_coverage

theorem slice21Parent17_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent17 10).all (fun inserted =>
      (parentRouteKeys slice21Parent17 Slice21Routes).contains
        (candidateKey slice21Parent17 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent17 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent17_pin10_coverage

theorem slice21Parent17_coverage :
    checkRegrowthRoster [slice21Parent17] Slice21Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice21Parent17 Slice21Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice21Parent17_pin00_coverage, slice21Parent17_pin01_coverage, slice21Parent17_pin02_coverage, slice21Parent17_pin03_coverage, slice21Parent17_pin04_coverage, slice21Parent17_pin05_coverage, slice21Parent17_pin06_coverage, slice21Parent17_pin07_coverage, slice21Parent17_pin08_coverage, slice21Parent17_pin09_coverage, slice21Parent17_pin10_coverage, Bool.true_and]

#print axioms slice21Parent17_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
