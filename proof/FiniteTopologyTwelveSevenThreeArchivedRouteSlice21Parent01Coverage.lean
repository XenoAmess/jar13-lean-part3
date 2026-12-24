module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice21Parent01Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice21Parent01_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent01 8).all (fun inserted =>
      (parentRouteKeys slice21Parent01 Slice21Routes).contains
        (candidateKey slice21Parent01 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent01 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent01_pin08_coverage

theorem slice21Parent01_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent01 9).all (fun inserted =>
      (parentRouteKeys slice21Parent01 Slice21Routes).contains
        (candidateKey slice21Parent01 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent01 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent01_pin09_coverage

theorem slice21Parent01_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent01 10).all (fun inserted =>
      (parentRouteKeys slice21Parent01 Slice21Routes).contains
        (candidateKey slice21Parent01 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent01 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent01_pin10_coverage

theorem slice21Parent01_coverage :
    checkRegrowthRoster [slice21Parent01] Slice21Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice21Parent01 Slice21Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice21Parent01_pin00_coverage, slice21Parent01_pin01_coverage, slice21Parent01_pin02_coverage, slice21Parent01_pin03_coverage, slice21Parent01_pin04_coverage, slice21Parent01_pin05_coverage, slice21Parent01_pin06_coverage, slice21Parent01_pin07_coverage, slice21Parent01_pin08_coverage, slice21Parent01_pin09_coverage, slice21Parent01_pin10_coverage, Bool.true_and]

#print axioms slice21Parent01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
