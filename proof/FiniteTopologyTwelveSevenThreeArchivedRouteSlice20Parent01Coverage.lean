module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice20Parent01Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice20Parent01_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent01 9).all (fun inserted =>
      (parentRouteKeys slice20Parent01 Slice20Routes).contains
        (candidateKey slice20Parent01 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent01 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent01_pin09_coverage

theorem slice20Parent01_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice20Parent01 10).all (fun inserted =>
      (parentRouteKeys slice20Parent01 Slice20Routes).contains
        (candidateKey slice20Parent01 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice20Parent01 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice20Parent01_pin10_coverage

theorem slice20Parent01_coverage :
    checkRegrowthRoster [slice20Parent01] Slice20Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice20Parent01 Slice20Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice20Parent01_pin00_coverage, slice20Parent01_pin01_coverage, slice20Parent01_pin02_coverage, slice20Parent01_pin03_coverage, slice20Parent01_pin04_coverage, slice20Parent01_pin05_coverage, slice20Parent01_pin06_coverage, slice20Parent01_pin07_coverage, slice20Parent01_pin08_coverage, slice20Parent01_pin09_coverage, slice20Parent01_pin10_coverage, Bool.true_and]

#print axioms slice20Parent01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
