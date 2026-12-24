module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice24Parent07Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice24Parent07_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent07 10).all (fun inserted =>
      (parentRouteKeys slice24Parent07 Slice24Routes).contains
        (candidateKey slice24Parent07 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent07 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent07_pin10_coverage

theorem slice24Parent07_coverage :
    checkRegrowthRoster [slice24Parent07] Slice24Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice24Parent07 Slice24Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice24Parent07_pin00_coverage, slice24Parent07_pin01_coverage, slice24Parent07_pin02_coverage, slice24Parent07_pin03_coverage, slice24Parent07_pin04_coverage, slice24Parent07_pin05_coverage, slice24Parent07_pin06_coverage, slice24Parent07_pin07_coverage, slice24Parent07_pin08_coverage, slice24Parent07_pin09_coverage, slice24Parent07_pin10_coverage, Bool.true_and]

#print axioms slice24Parent07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
