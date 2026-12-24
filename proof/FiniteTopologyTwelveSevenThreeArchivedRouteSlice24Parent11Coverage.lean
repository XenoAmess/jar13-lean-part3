module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice24Parent11Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice24Parent11_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent11 10).all (fun inserted =>
      (parentRouteKeys slice24Parent11 Slice24Routes).contains
        (candidateKey slice24Parent11 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent11 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent11_pin10_coverage

theorem slice24Parent11_coverage :
    checkRegrowthRoster [slice24Parent11] Slice24Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice24Parent11 Slice24Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice24Parent11_pin00_coverage, slice24Parent11_pin01_coverage, slice24Parent11_pin02_coverage, slice24Parent11_pin03_coverage, slice24Parent11_pin04_coverage, slice24Parent11_pin05_coverage, slice24Parent11_pin06_coverage, slice24Parent11_pin07_coverage, slice24Parent11_pin08_coverage, slice24Parent11_pin09_coverage, slice24Parent11_pin10_coverage, Bool.true_and]

#print axioms slice24Parent11_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
